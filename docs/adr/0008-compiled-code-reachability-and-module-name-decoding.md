# ADR-0008: Compiled-code `_redArg` allowlist and closed-form module-name decoding

## Status

Accepted

## Context

Two verification readers bridge compiled Lean/Lake artifacts into pure proved decision procedures: `LeanIntent/Execution/Code.lean` identifies which compiler-generated IR declarations count as an implementation's compiled code, and `LeanIntent/Required/ModuleName.lean` decodes module names and Lake package identifiers printed by `lake query --json`. Both rely on exact Lean v4.37.1 source properties that must be re-verified on toolchain upgrades (#80).

## Decision

### Compiled-code allowlist (`LeanIntent/Execution/Code.lean`)

- `isCompiledCodeOf isConst impl d` counts only `impl` itself and declarations `d` not present as constants in the environment (`!isConst d`) whose name is formed by appending `_redArg` to a compiled copy of `impl`.
- **Lean v4.37.1 compiler provenance**:
  - `Lean/Compiler/LCNF/ReduceArity.lean` (lines 157–205, specifically lines 172 and 197): when a declaration has unused parameters (such as erased type or proof parameters kept by `ToMono.lean` lines 139 and 395), reduce-arity emits a copy named `<decl>._redArg` and turns `<decl>` into an `@[inline]` wrapper calling it. A caller that gives the wrapper all its parameters may then call only the copy, having inlined the wrapper, while one that applies it to fewer keeps a closure of `<decl>` itself, since the simplifier that runs after reduce-arity inlines no partial application (`Lean/Compiler/LCNF/Passes.lean` lines 128–130, `Lean/Compiler/LCNF/Simp/Config.lean` line 31, `Lean/Compiler/LCNF/Simp/InlineCandidate.lean` lines 99–100); both run `<decl>`'s code and both are counted. Line 172 is the single site producing `_redArg` names.
  - Rejecting environment constants (`isCompiledCodeOf_const`) prevents a user declaration named `impl._redArg` from spoofing compiled code.
- **Deliberately excluded compiler artifacts** (documented remedies live in `docs/execution.md`):
  - Extracted closed terms `c._closed_i` (`Lean/Compiler/LCNF/ExtractClosed.lean`, lines 216–233): cached and shared across unrelated declarations, so reaching one does not establish running `c`.
  - Lifted lambdas from inlined `c`: reached only when callers inline `c`.
  - Specializations `c._at_.caller.spec_i` (`Lean/Compiler/LCNF/Specialize.lean`, lines 30 and 315–318): origin metadata lives in a module-private compiler cache that `lean-intent` does not read (remedy: `@[nospecialize]`, `Lean/Compiler/LCNF/SpecInfo.lean` lines 197–198).

### Closed-form ASCII module-name and package-ID decoding (`LeanIntent/Required/ModuleName.lean`)

- `Required.moduleName?` accepts only dot-separated segments where each segment begins with an ASCII letter followed by ASCII letters, digits, `_`, or `'`, and fails on every other string.
- `Required.packageId?` extends the same closed ASCII segment discipline with `'-'` (`isPackagePart`, accepting hyphenated Lake package names such as `lean-intent` while rejecting empty strings, guillemets, whitespace, and non-ASCII characters), proved exact (`packageId?_eq_some_iff`), non-empty (`packageId?_ne_empty`), character-bounded (`packageId?_chars`), and injective (`packageId?_inj`), for decoding `ModuleSetup.package?` strings from `lake query --json +<Module>:setup` via `Required.Read.queryPackage` (while projects using Lake's API or package names outside this closed ASCII form pass `Required.lakePackageId pkg`, i.e., `pkg.id?`, directly).
- **Why general decoding of `Lean.Name.toString` is unsafe**: `escapePart` (`Init/Data/ToString/Name.lean`, lines 55–64 at Lean v4.37.1) wraps components containing `.` in `«...»` while leaving components that already contain `»` untouched, so the single-component names `a.b` and `«a.b»` both print as `«a.b»`. A lenient decoder could map a built module name to an unbuilt module and pass with exit `0`.
- Restricting to the closed ASCII form makes decoding provably injective (`moduleName?_inj`, `packageId?_inj`), while projects with non-ASCII or escaped module/package names pass `Lake.Module` names and `Required.lakePackageId pkg` directly via Lake's API instead of `queryModules`/`queryPackage`.

### Bounded reachability worklist and `Stored` isolation (`LeanIntent/Execution/Read.lean`)

- `Execution.Read.buildTable` builds the finite reachability table for `reachesIn` by structural recursion over a fuel bound (`s.constCount + 1`, where `LeanIntent.Imported.Stored.constCount` sums `d.constNames.size + d.extraConstNames.size + (IR.declMapExt.getModuleIREntries env i).size` across `env.header.moduleData`), returning `none` if fuel expires with non-empty work (so `reachesIn` fails closed with an error rather than returning a truncated table; `Environment.getModuleIdxFor?` is unexposed in Lean's module system, so relating `inCone` directly to `s.constCount` is left outside the module proof).
- Whenever `buildTable` returns `some table`, `buildTable_within` and `buildTable_within_succ` prove `Execution.Within (fun n => table.getD n []) root table.size` and `table.size + 1`, `buildTable_reach_eq_reached_iff` proves `Execution.reach` with `table.size + 1` fuel agrees with `Execution.Reaches`, and `buildTable_reach_ne_exhausted` rules out `.exhausted`, eliminating the unreachable `.exhausted` branch in `reachesIn`.
- Per #63 ([ADR-0009](0009-environment-extension-loading-and-reader-guards.md)), `irRefs`, `importersOf`, `reachesIn`, `filterReached`, and `executableIn` operate solely on `LeanIntent.Imported.Stored` (with `reachesIn`, `filterReached`, and `executableIn` returning `Except String ...`) rather than threading an `Environment`, and `importedModuleOf` is removed; `Execution.Read.check` routes through `checkWith` and `readExecutable` (calling `LeanIntent.Imported.stored root opts`) while the module's `MetaM` entry points remain guarded with `LeanIntent.asking` (inventoried in [ADR-0009](0009-environment-extension-loading-and-reader-guards.md#5-exhaustive-reader-guard-inventory-across-modules)).

### Isolated-worker protocol for `O(1)` `CompactedRegion` memory (`LeanIntent/Execution/Worker.lean`)

- Calling `Lean.importModules` sequentially across `N` executables in one process retains every mapped `CompactedRegion` until OS process exit (`Lean/CompactedRegion.lean` line 16 at Lean `v4.37.1`). Reclaiming them in-process via `Environment.freeRegions` or `withImportModules` is ruled out in library modules by Regula `RG1006` (both are `unsafe`) and `LOADED` (`withImportModules` is refused), and spawning child OS processes inside `LeanIntent.*` is ruled out by `PROCESS` ([ADR-0003](0003-runtime-process-audit-and-exemptions.md)).
- Instead, `LeanIntent/Execution/Worker.lean` (importing only `LeanIntent.Execution`, which publicly re-exports `LeanIntent.Codec.Text`) and `LeanIntent/Execution/Read.lean` expose a caller-transport isolated-worker protocol (`readInputs`, `readExecutable`, `runExecutablePayload`, `runExecutableWorker`, `inspectVia`, `checkInputsWith`, `checkStrictInputsWith`, `checkIsolated`, `checkStrictIsolated`, `checkWith`, `checkStrictWith`) matching `LeanIntent/Execution/Lake.lean`'s `PROCESS`-compliant boundary: the gate driver supplies only the thin `IO.Process.spawn` transport, while `lean-intent` owns target selection (`targetsFor`, proved equivalent to checking any superset when both `Read.executableIn` calls succeed via `mem_targetsFor`, `report_congr_targets`, `strictFindings_congr_targets`, `strictReport_congr_targets`, and `Read.executableIn_matchesOnTargets`), response validation (`validateResponse`, `validateResponses`, `finish`, `finishStrict`, proved exact via `validateResponse_eq_ok_iff`, `validateResponses_eq_ok_iff`, `finish_eq_ok_iff`, `finishStrict_eq_ok_iff`, `finishStrict_findings_eq_nil_iff`, and `Read.executableIn_valid`), and canonical lossless `LeanIntent.Codec` wire serialization (`encodeRequest`/`decodeRequest`, `encodeExecutable`/`decodeExecutable`, `encodeInputs`/`decodeInputs`, `encodeModules`/`decodeModules`, proved via `ofNameParts_nameParts`, `decodeWith_eq_ok_iff`, and `encodeWith_injective` rather than Lean's lossy string-based `ToJson Name`/`FromJson Name`).

## Consequences

- Toolchain upgrades (#80) must re-check `ReduceArity.lean` line 172, `Init/Data/ToString/Name.lean` lines 55–64, `Lean/Compiler/ModPkgExt.lean` lines 40–53, `Lake/Config/Package.lean` lines 163–164, and `Lake/Build/Module.lean` line 779.
- Dependency-package disambiguation via `Environment.getModulePackageByIdx?` / `Environment.getModulePackage?` (`modPkgExt`) and `checkBuiltPackages` admission is implemented in #78 (`LeanIntent/Required.lean`, `LeanIntent/Required/ModuleName.lean`, `LeanIntent/Required/Lake.lean`, `LeanIntent/Required/Read.lean`, and `LeanIntentCLI/Main.lean`).
