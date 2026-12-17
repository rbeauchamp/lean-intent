# The executable that runs a deliverable

**The executable that runs a deliverable** (`LeanIntent.Runs`, `LeanIntent.Execution`, `LeanIntent.Execution.Read`, `LeanIntent.Execution.lakeExecutables`): a value a project declares for each executable target meant to run a deliverable, naming the target as its Lake configuration does; the check, read from the finished build, that each such executable's entry point, the `main` of its root module and what it imports, reaches the deliverable's recorded implementation through the code the build compiled, refusing a claim where it does not and naming the deliverable, the executable and the implementation; the report of each deliverable that no executable runs, as a library function is; and theorems stating what the check decides.

Modules: `LeanIntent/Execution.lean` (the value, the search with its theorems, and the decision with its theorems, which import no more of Lean than the rest of the core), `LeanIntent/Execution/Code.lean` (which compiled declarations are an implementation's code, which imports nothing), `LeanIntent/Execution/Worker.lean` (per-executable request/input records, target-filtering congruence, response validation, and lossless wire codecs built on `LeanIntent.Codec`, which imports only `LeanIntent.Execution`, which publicly re-exports `LeanIntent.Codec.Text`), `LeanIntent/Imported.lean` (the stateless wrapper keeping unloaded `importModules` private behind `Stored`), `LeanIntent/Loaded.lean` (the extension-loading guard), `LeanIntent/Execution/Read.lean` (reading the build and orchestrating in-process or isolated-worker checks, which imports all of Lean) and `LeanIntent/Execution/Lake.lean` (reading the executables from Lake's configuration, which imports Lake's).

**Complete in this version:** the value, the search and the decision with their theorems, the reader a gate calls and the reading of Lake's configuration. What an executable does when it runs, beyond which declarations of its compiled code its entry point reaches, is not established; see [What is trusted](#what-is-trusted).

[The implementation check](implementation.md) binds a deliverable to the constant a project records as its implementation—either directly via `LeanIntent.Implementation d` (`subject : W`) or through a proof-side projection via `LeanIntent.ImplementationVia d view` (`subject : A`, `view : A → W`)—with the proof that it meets the record. It does not say that a program runs that constant: a project can record and prove `sortProgram` while its executable's `main` calls another function, and every proof the gate reads would still pass. This check closes that gap for each executable a project says runs a deliverable, checking compiled IR reachability (and, in strict mode, `Lean.isNoncomputable`) directly on the recorded executing constant `subject` even when `ImplementationVia`'s `view` lives in a proof module the executable never imports or is `noncomputable`.

## What a project declares

For each executable target that is meant to run a deliverable, one value, in a module that imports the deliverable and that the gate reads:

```lean
import LeanIntent.Execution

/-- The executable `sorter` runs the sorting deliverable. -/
def sorterRuns : LeanIntent.Runs sortingDeliverable where
  executable := `sorter
```

The executable is named as the project's Lake configuration names the target: `` `sorter `` for a `[[lean_exe]]` table of `lakefile.toml` whose `name` is `"sorter"`, or a `lean_exe sorter` of `lakefile.lean`. The reader reads the name as the kernel reduces it to `Name.str` and `Name.num` applied to literals, so write it as a name literal; a name computed by a function, such as one built with `++`, is an error of the reader naming the value. The value names the deliverable in its type and is declared after it, so, like an implementation's value, it enters no answer's text and the confirmations stand. A deliverable that two executables run has two values, one naming each.

A deliverable that no executable is meant to run, such as a library function that other programs call, has none, and the check reports it as run by no executable.

## What it decides

The search (`Execution.reach`) is given the names each name refers to, `refs`, and decides whether a target is reached from a root through them (`Execution.Reaches`). It visits each name once, with a set of the names it has visited, and spends one unit of fuel on each.

| Theorem | What it establishes |
|---|---|
| `reach_reached` | the search reports the target reached only when it is reached |
| `reach_unreached` | the search reports the target unreached only when it is not reached |
| `reach_exhausted` | the search runs out of fuel only when no list of as many names as its fuel holds every name reached |
| `reach_eq_reached_iff` | given such a list, the search reports the target reached exactly when it is reached |
| `reaches_prune_iff` | when every name that refers to a name a predicate keeps is kept too, and the target is kept, the target is reached through the references of the kept names exactly when it is reached through all of them |

The decision (`Execution.findings`) reads the project's deliverables, the implementation recorded for each and those declared awaiting theirs, as [the implementation check](implementation.md#what-a-gate-reads) reports them, the executables (`Execution.Executable`: its name, its root module, whether that module and what it imports declare `main`, and which of the implementations asked about `main` reaches) and the claims (`Execution.Claim`), and lists what is wrong:

- **No deliverable** (`noDeliverable`): a project that declares none has nothing to run, never a pass.
- **A claim tied to no deliverable** (`untied`), naming it: its type names a deliverable the modules read do not declare, or a term in place of a deliverable's constant.
- **A claim naming an executable the project does not declare** (`unknownExecutable`), naming the claim and the executable: an executable the check is not given is never treated as running nothing.
- **An executable with no entry point** (`noEntryPoint`), naming it and its root module: neither the root module nor what it imports declares `main`.
- **A claim of a deliverable with no implementation recorded and none awaited** (`unimplemented`), naming the deliverable and the executable; the implementation check refuses that deliverable too.
- **A claim whose executable's entry point does not reach the implementation** (`unreached`), naming the deliverable, the executable, whose entry point is the `main` its root module imports, and the implementation, by its module and its name.

| Theorem | What it establishes |
|---|---|
| `findings_eq_nil_iff` | for every list of deliverables, implementations, awaited deliverables, executables and claims, the decision finds nothing exactly when there is a deliverable, every executable has an entry point, and every claim names a deliverable of the project and an executable of it, and either the deliverable is declared awaiting its implementation, or an implementation is recorded for it and the entry point of every executable of that name reaches every implementation recorded for it (`Accounted`, stated over the lists and sharing no definition with the decision) |
| `findings_sound` | each finding holds of the lists, and names the claim, executable or deliverable it is about |
| `mem_reached` | the report lists a deliverable, an executable and an implementation as reached exactly when a claim says the executable runs the deliverable, which is the project's and is not declared awaiting its implementation, the implementation is recorded for it, and the entry point of an executable of that name reaches it; so a deliverable declared awaiting its implementation is never listed as reached |
| `mem_awaiting` | the report lists a deliverable and an executable as awaiting exactly when a claim says the executable runs the deliverable, which is the project's and is declared awaiting its implementation |
| `mem_notRun` | the report lists a deliverable as run by no executable exactly when it is the project's and no claim names it |
| `mem_idle` | the report lists an executable as running no deliverable exactly when it is the project's and no claim names it |
| `listed_of_nil` | where the decision finds nothing, each claim is listed as awaiting or, for every implementation recorded for its deliverable, as reached |
| `idleFindings_eq_nil_iff`, `idleFindings_exempt_eq_nil_iff`, `notRunFindings_eq_nil_iff`, `noncomputableFindings_eq_nil_iff`, `unknownExemptionFindings_eq_nil_iff`, `duplicateExemptionFindings_eq_nil_iff`, `claimedExemptionFindings_eq_nil_iff`, `exemptFindings_eq_nil_iff` | each strict-mode finding group is empty exactly when, respectively, every executable is claimed (`exempt = []`), every non-exempt executable is claimed, every deliverable is claimed, no claimed non-awaiting deliverable has a recorded implementation marked noncomputable, every entry in `exempt` names an executable in `es`, `exempt` has no duplicates (`exempt.Nodup`), `exempt` is disjoint from all `Runs` claims, and all three exemption conditions hold together |
| `strictFindings_eq_nil_iff`, `strictFindingsWith_eq_nil_iff`, `strictAccountedWith_nil_iff` | `strictFindings ... exempt` is empty exactly when `StrictAccountedWith` holds (`Accounted`, every non-exempt executable is claimed, every deliverable is claimed, no claimed non-awaiting deliverable binds a recorded implementation in `ncs`, and every entry in `exempt` exists in `es`, is not duplicated, and is claimed by no `Runs` declaration); when `exempt = []`, `StrictAccountedWith` reduces to `StrictAccounted` (`strictAccountedWith_nil_iff`, `strictFindings_eq_nil_iff`) |
| `exemptFindings_nil`, `idleFindings_nil_exempt`, `strictFindings_nil_exempt`, `strictReport_nil_exempt`, `finishStrict_nil_eq_finish` | with `exempt = []`, the allowlist findings are empty, `idleFindings` and `strictFindings` equal their zero-exemption formulas term for term, `strictReport` equals `report` with its findings replaced by `strictFindings` (so its `idle` list is `report`'s), and `finishStrict` equals `finish ... true` |
| `strictFindings_sound` | each finding emitted by `strictFindings` (with or without `exempt`) holds of the lists (`Finding.Holds ds is as es cls ncs exempt`) |
| `mem_strictIdle`, `idle_eq_nil_of_strict`, `notRun_eq_nil_of_strict`, `exists_nonExempt_of_strict` | `strictReport`'s `idle` list holds each non-exempt executable named by no `Runs` claim (`mem_strictIdle`); when `strictFindings ... exempt` is empty, `strictReport`'s `idle` and `notRun` lists are both empty for every `exempt`, and at least one non-exempt executable in `es` has `entry = true` and is claimed by a `Runs` declaration |
| `mem_targetsFor`, `report_congr_targets`, `strictFindings_congr_targets`, `strictReport_congr_targets`, `Read.executableIn_matchesOnTargets` | when both `Read.executableIn` calls succeed, restricting an executable's checked target list to `targetsFor` yields the exact same `report` and `strictReport` (for every `exempt` allowlist) as checking any superset containing `targetsFor` |
| `validateResponse_eq_ok_iff`, `validateResponses_eq_ok_iff`, `finish_eq_ok_iff`, `finish_findings_eq_nil_iff`, `finish_strictFindings_eq_nil_iff`, `finishStrict_eq_ok_iff`, `finishStrict_findings_eq_nil_iff`, `Read.executableIn_valid` | `validateResponse`, `validateResponses`, `finish`, and `finishStrict` accept an executable worker result exactly when its name, root module, entry-point/reaches consistency, target membership, count, and order match the requests; every `.ok` result of `Read.executableIn` passes `validateResponse`, and `finish` / `finishStrict`'s empty-findings conditions agree with `Accounted` / `StrictAccounted` / `StrictAccountedWith` |
| `ofNameParts_nameParts`, `decodeWith_eq_ok_iff`, `decodeWith_encodeWith`, `encodeWith_injective` (and concrete `Request`, `Executable`, `Inputs`, `Modules` codecs) | every worker wire codec (`encodeRequest`/`decodeRequest`, `encodeExecutable`/`decodeExecutable`, `encodeInputs`/`decodeInputs`, `encodeModules`/`decodeModules`) round-trips losslessly over every `Lean.Name` and record value, accepts a string exactly when it equals the canonical encoding, and is injective |

### Strict opt-in mode

Default `Execution.Read.check mods exes` (`strict := false`) preserves library-friendly behavior: deliverables without a `Runs` claim are reported in `Report.notRun` and executables without a `Runs` claim are reported in `Report.idle`, without adding findings.

For projects where every deliverable must be reached by an executable and every non-exempt executable must account for a deliverable—and where a `noncomputable` subject bound under `Runs` must be rejected directly—opt into strict mode via `LeanIntent.Execution.Read.check mods exes (strict := true)` or `LeanIntent.Execution.Read.checkStrict mods exes` (or, with worker isolation, `checkStrictWith`, `checkStrictInputsWith`, `checkStrictIsolated`, or `strict := true` on `checkWith`, `checkInputsWith`, or `checkIsolated`). Strict mode runs `Execution.strictReport` / `Execution.strictFindings` and emits three additional core strict findings:

- **A non-exempt executable named by no `Runs` claim** (`idleExecutable`), naming the executable.
- **A deliverable named by no `Runs` claim** (`deliverableNotRun`), naming the deliverable.
- **A `noncomputable` implementation subject bound under `Runs`** (`noncomputableSubject`), naming the deliverable, executable, and implementation constant: `Execution.Read.readInputs` (called by `check`, `checkStrict`, `checkWith`, `checkStrictWith`, and isolated Phase 1 workers) inspects `Lean.isNoncomputable env c.name` in the gate's loaded environment (`Loaded env` via `LeanIntent.asking`, reading Lean's `noncomputableExt` persistent tag extension across module boundaries) for each recorded implementation constant.

#### Closed non-deliverable executable allowlist

Packages that ship both deliverable-running executables and internal build, verification, or gate tool executables pass a closed allowlist `exempt : List Name := []` to the strict entry points (`checkStrict`, `checkStrictWith`, `checkStrictInputsWith`, `checkStrictIsolated`, or pure `strictFindings`, `strictReport`, `Inputs.strictReport`, `finishStrict`). Non-strict entry points (`check`, `checkWith`, `checkInputsWith`, `checkIsolated`, `Inputs.report`, `finish`) do not accept `exempt`, making an exemption list under `strict := false` unrepresentable by types. When `exempt` is omitted or `[]`, strict mode preserves exact zero-exemption `StrictAccounted` behavior (`strictFindings_nil_exempt`, `strictReport_nil_exempt`, `finishStrict_nil_eq_finish`, `strictAccountedWith_nil_iff`, `strictFindings_eq_nil_iff`, `idle_eq_nil_of_strict`).

Exempting an executable removes only the requirement that a `Runs` declaration claim it; every other strict invariant stays at full strength and the allowlist itself fails closed:

- **Entry-point verification stays mandatory for every executable:** exempt and non-exempt executables alike remain in `exes` / `es`, are imported and validated by `validateResponse` / `validateResponses`, and fail with `noEntryPoint` unless their root module and what it imports declare `main` (`Accounted` requires `∀ e ∈ es, e.entry = true`, which `Read.executableIn` sets from ``s.contains `main``). Both in-process and under worker isolation, `targetsFor` requests no implementation targets (`[]`) for an unclaimed exempt executable, so `Read.executableIn` checks `main` without walking IR reachability for unused targets (producing the exact same `strictReport` as checking any superset of targets whenever both `Read.executableIn` calls succeed, by `strictReport_congr_targets` and `Read.executableIn_matchesOnTargets`).
- **Unknown or stale allowlist entry** (`unknownExemption`), naming the executable: every name in `exempt` must match an executable in `es`, so renaming or removing an internal tool executable fails the gate instead of leaving a stale exemption.
- **Duplicate allowlist entry** (`duplicateExemption`), naming the executable: `exempt` must have no duplicates (`exempt.Nodup`).
- **Contradicted allowlist entry** (`claimedExemption`), naming the claim and the executable: no executable in `exempt` may also be named by any `Runs` claim in `cls`, so promoting an internal tool to a deliverable-running executable (or claiming an exempt executable) fails closed until the exemption is removed.
- **Deliverables and anti-vacuity:** `exempt` applies only to executables, never to deliverables (`deliverableNotRun` and `notRun_eq_nil_of_strict` still require every deliverable in `ds` to be claimed, and `noncomputableSubject` still rejects every recorded `noncomputable` implementation of a claimed non-awaiting deliverable). Because `ds ≠ []` and no `Runs` claim may name an exempt executable, passing strict mode guarantees at least one non-exempt, claimed executable with `entry = true` (`exists_nonExempt_of_strict`)—exempting every executable in `es` never passes vacuously.
- **Consistent `Report.idle`:** in strict mode, `strictReport.idle` excludes executables in `exempt` (`mem_strictIdle`), matching `idleFindings` one-for-one; when `strictFindings ... exempt = []`, both `strictReport.idle = []` (`idle_eq_nil_of_strict`) and `strictReport.notRun = []` (`notRun_eq_nil_of_strict`) hold for every `exempt` (and when `exempt = []`, `strictReport.idle` reduces identically to `report.idle`).

```lean
let exes := LeanIntent.Execution.lakeExecutables (← projectPackage)
let internalTools : List Lean.Name := [`auditTool, `gateTool]
let run ← LeanIntent.Execution.Read.checkStrictIsolated mods exes
  (runWorker "--worker-modules") (runWorker "--worker-executable") (exempt := internalTools)
```

The decisions, each made on the owner's behalf, which a later change can reverse:

- **What an executable runs is declared, and checked, rather than inferred from names.** A claim names the executable target. In default mode (`strict := false`), a deliverable no claim names is reported as run by no executable rather than refused, since a library's deliverables are run by its users' programs, and an executable no claim names is reported as running no deliverable (projects wanting refusals opt into `strict := true` / `checkStrict` above). Such an executable may be one whose `Runs` declaration was forgotten: a project whose executable runs a deliverable declares that claim, so that the check reads what the executable runs.
- **A deliverable declared awaiting its implementation is reported as awaiting, never as reached**, even where an implementation is also recorded beside the declaration, which the implementation check refuses.
- **An executable without an entry point is refused whether or not a claim names it**, since a gate that cannot read its entry point can say nothing of what it runs.
- **Every implementation recorded for a claimed deliverable must be reached, by every executable of the name the claim gives.**
- **Reaching is through the code the build compiled, not through every constant a declaration mentions, and the implementation is reached where its compiled code is**. A constant mentioned only in a type or a proof is part of no program, so following it would pass a `main` that uses only the proof that the implementation fulfils its record; and the kernel's value of a `partial` definition, or of a constant `implemented_by` replaces, is not the code that runs. The reader follows the IR the build stored, the code it emitted as C, and counts the implementation reached where the implementation itself, or a copy reduce-arity made of it, is. The next section says what is read and why.

## What a gate reads

`LeanIntent.Execution.Read.check mods exes (strict := false)` (and `LeanIntent.Execution.Read.checkStrict mods exes (exempt := [])` for strict mode, with optional closed non-deliverable allowlist `exempt`), given the project's modules as Lake lists them, the same list given to the other checks, and the executables as Lake's configuration declares them (`LeanIntent.Execution.lakeExecutables`, every `lean_exe` target of the package by its name and root module), reads everything through Lean and Lake, and parses no source text: `readInputs mods` collects the deliverables as `LeanIntent.Confirmation.Read.check` finds them, the implementations and awaited deliverables as `LeanIntent.Implementation.Read.check` reports them (`implementations` and `awaiting`), every constant of the modules whose type reduces to `LeanIntent.Runs _` (`Confirmation.Read.declaredIn`, which refuses an unsafe or partial one), the deliverable its type names (`Implementation.Read.constOf?`) and the executable its value names, reduced by the kernel (`Render.readWhnf`, `ctorArgs` on `Runs.mk`, and `nameLit` over `Name.anonymous`, `Name.str`, and `Name.num` with literals, failing on anything else), and the `noncomputable` subset (`Lean.isNoncomputable env c.name` in the gate's loaded environment); and, for each executable, what the build stored of its root module and what it imports, read through `LeanIntent.Imported.stored` (`LeanIntent/Imported.lean`) into a `LeanIntent.Imported.Stored` (`importModules` with default `loadExts := false`, running no `initialize` declarations of the executable and exposing only `contains`, `moduleOf`, `modules`, `irDecl?`, and `constCount` with no `Environment` escaping). Every `MetaM` entry point (`check`, `checkStrict`, `checkWith`, `checkStrictWith`, `readInputs`, `claims`, `claimOf`, `nameLit`) begins with `LeanIntent.asking` ([ADR-0009](adr/0009-environment-extension-loading-and-reader-guards.md)). When `strict := true`, `Inputs.report` (via `finish`) returns `strictReport` with `exempt := []` using the recorded `noncomputables`; the `checkStrict*` entry points route through `finishStrict` and `Inputs.strictReport` with the caller's `exempt` list. The entry point is that import's `main`: Lean's code generator writes the program's entry point for the one module that declares `main`, and two modules that both declare it cannot be imported together.

From `main`, the reader walks the IR the build stored, as Lean finds it for each declaration (`IR.findEnvDecl`, [`Lean/Compiler/IR`](https://github.com/leanprover/lean4/tree/v4.37.1/src/Lean/Compiler/IR)): each declaration leads to those its IR body calls (`IR.Expr.fap`) or makes a closure of (`IR.Expr.pap`), collected by `bodyRefs` and `altsRefs` via a mutual match over every constructor of the closed IR syntax (`IR.Expr` in `Lean/Compiler/IR/Basic.lean` lines 177–206, `IR.Alt` and `IR.FnBody` lines 216–248, `IR.Decl` lines 354–357) with no wildcard, so that a constructor a later Lean adds fails the library's build rather than going unread (`irRefs`). A declaration with no stored IR, or whose IR declares it `extern`, implemented in another language, leads nowhere. At Lean v4.37.1, `IR.findEnvDecl` (`Lean/Compiler/IR/CompilerM.lean` lines 142–143) looks a declaration up by its module index in that module's IR entries first and then in its `.olean` entries (`Lean/Compiler/LCNF/Basic.lean` lines 1260–1269), with empty extension state in an `importModules` environment (`addImportedFn`, `CompilerM.lean` line 85). A file outside Lean's module system stores every IR declaration in its `.olean` (`CompilerM.lean` lines 83–111, `else entries`), which `importModules` reads (`ImportedModule.irData?`, `Lean/Environment.lean` lines 2446–2454); a file of the module system stores every IR declaration, its body included, in its `.ir` (`CompilerM.lean` lines 120–140, `Environment.lean` lines 2279–2295), while keeping each `meta` declaration and public boxed wrapper of an `extern` declaration in its `.olean` and turning every other public declaration into an `extern` entry while omitting non-`meta` private declarations (`CompilerM.lean` lines 93–110). `importModules` at its default level (`private`) loads the `.ir` of every imported module (`Environment.lean` lines 2501–2506, 2508–2515, 2578–2593, and 2918–2929); where a module's `.ir.sig` is missing, Lean reads instead what its `.olean` keeps (`Environment.lean` lines 2446–2448 and 2494–2500), whose opaque `extern` entries have no callees so the walk can only find fewer reaches, and where `.ir.sig` is present and `.ir` is missing, reading the executable fails. A declaration without a constant in the environment gets its module index from the IR's `extraConstNames` (`CompilerM.lean` lines 229–233; `Environment.lean` lines 2261, 2276, and 2823–2825), so `Environment.getModuleIdxFor?` (`Environment.lean` lines 319–325, 1017–1019) attributes it to the module whose IR entries hold it while `Environment.contains` (`Environment.lean` lines 1329–1330) reads constants only. The reader reconstructs no environment extension's state and runs no part of the compiler: the IR is the code the build emitted, with types and proofs erased, `partial` definitions, `implemented_by` and `csimp` replacements already resolved, and functions already inlined.

The implementation is reached where its compiled code is (`isCompiledCodeOf`, in `LeanIntent/Execution/Code.lean`): the implementation `c` itself, or a declaration with stored IR that the environment holds no constant of (`Environment.contains`) and whose name is that of `c`'s compiled code followed by `_redArg`. Where a declaration has a parameter its body does not use, reduce-arity names the copy of its body over the parameters it uses that way and makes the declaration a wrapper marked `inline`, so a caller that gives a polymorphic implementation, or one taking a proof, all its parameters may call only `c._redArg`, while one that applies it to fewer keeps a closure of `c` itself, which the simplifier does not inline; both count, and calling either runs `c`'s code (a decision made on the owner's behalf). No other declaration the compiler makes counts: a closed term extracted from `c`'s code, `c._closed_i`, is shared with every later declaration that holds the same term, so reaching it need not run `c`; a lambda lifted out of `c`'s code is reached only where a caller inlined `c`; and a specialization of `c`, `c._at_.caller.spec_i`, is recorded only in a cache that Lean keeps private to its compiler. A constant of the environment other than the implementation is never counted, whatever its name (`isCompiledCodeOf_const`), and `isCompiledCodeOf_iff` states the rule in other terms. The Lean v4.37.1 compiler provenance for these rules (`ReduceArity.lean` lines 156–205, `ToMono.lean` lines 139 and 395, `Passes.lean` lines 128–130, `Simp/Config.lean` line 31, `Simp/InlineCandidate.lean` lines 99–100, `ExtractClosed.lean` lines 216–233, `Specialize.lean` lines 30 and 315–318, and `SpecInfo.lean` lines 197–198 for `@[nospecialize]`) is recorded in [ADR-0008](adr/0008-compiled-code-reachability-and-module-name-decoding.md).

The walk refuses a claim although the program runs the implementation in these cases:

- an implementation the compiler inlined where it is called, whatever it then reaches of the implementation's lambdas or closed terms: mark the implementation `@[noinline]`;
- an implementation the compiler specialized at a caller, such as one with an instance parameter that `main` calls with a known instance: mark the implementation `@[nospecialize]`, under which the compiler specializes none of its parameters;
- an implementation that `implemented_by` or a `csimp` theorem replaces, whose callers' code calls the replacement: record as the deliverable's implementation the constant the program runs;
- an implementation reached only through a module initializer, which the program runs before `main` and which `main`'s code does not call: a known false refusal, which the check does not remove.

An implementation marked `@[extern]` is reached where code that `main` reaches calls it, and its code in another language is trusted.

It follows only declarations of the modules whose imports reach the module that declares the implementation (`importersOf`), since a declaration's code calls only declarations of modules its own imports reach; `reaches_prune_iff` states that this loses no path, given that fact about Lean, which is trusted. So the reader never reads the code of Lean's own libraries, and a gate's cost grows with the project's modules between the implementation and the entry point. For each declaration kept that is the implementation's compiled code, the walk records the implementation too, an entry that stands for that fact rather than for a call. The verdict is `Execution.reach` over what the walk recorded, with fuel `table.size + 1`, and the implementation is asked for by its module and its name, so a constant of the same name in another module is not it. It returns a `Report`:

| Field | What it holds |
|---|---|
| `findings` | what is wrong; empty exactly when `Accounted` holds in default mode, `StrictAccounted` in zero-exemption strict mode, or `StrictAccountedWith` in strict mode with `exempt`, as above |
| `reached` | each deliverable, executable and implementation such that a claim says the executable runs the deliverable and its entry point reaches the implementation |
| `awaiting` | each deliverable and executable such that a claim says the executable runs the deliverable, which is declared awaiting its implementation |
| `notRun` | each deliverable that no claim says an executable runs |
| `idle` | each executable that no claim names in default mode (`mem_idle`), or each non-exempt executable that no claim names in strict mode (`mem_strictIdle`) |

A gate runs it with the other checks, from the project's top level under `lake env lean gate.lean`, loading the package with Lake's own loader, as lean-intent's `tools/check.lean` does:

```lean
import Lake
import Lake.Load.Package
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read
import MyProject.Deliverables
import MyProject.Implementations
import MyProject.Runs

/-- The project's package, as Lake's loader reads `lakefile.toml`. -/
def projectPackage : IO Lake.Package := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let some lake := lake? | throw <| IO.userError "Lake found no Lake installation"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok env => pure env
    | .error e => throw <| IO.userError e
  let wsDir ← IO.currentDir
  let some pkg ← (Lake.loadPackage
      { lakeEnv, wsDir, relConfigFile := "lakefile.toml", configLang? := some .toml }).toBaseIO
    | throw <| IO.userError "Lake could not load lakefile.toml"
  return pkg

run_meta do
  let mods := #[`MyProject.Deliverables, `MyProject.Implementations, `MyProject.Runs]
  let exes := LeanIntent.Execution.lakeExecutables (← projectPackage)
  let run ← LeanIntent.Execution.Read.check mods exes
  unless run.findings.isEmpty do
    throwError "the executables do not run what they claim: {repr run.findings}"
  for d in run.notRun do
    Lean.logInfo m!"{d} is run by no executable"
```

Every executable's root module must be built before the gate runs (`lake build` of the executables, or of their root modules), since the reader imports it.

### Memory behavior and bounded-memory multi-executable checking

Calling `LeanIntent.Execution.Read.check` in-process loads each executable's transitive `.olean` and `.ir` closure via `LeanIntent.Imported.stored` (`Lean.importModules`). At Lean `v4.37.1`, objects inside a `CompactedRegion` carry no reference counts (`Lean/CompactedRegion.lean` line 16) and `importModules` retains every mapped `CompactedRegion` until OS process exit; freeing them in-process requires `unsafe Lean.Environment.freeRegions` (`Lean/Environment.lean` line 2183), which Regula `RG1006` forbids in claimed library modules and which is unsafe if any reference escapes, while `PROCESS` ([ADR-0003](adr/0003-runtime-process-audit-and-exemptions.md)) forbids compiled library code from spawning child OS processes (`IO.Process.spawn`). Consequently, running `Execution.Read.check` in-process over `N` distinct executables accumulates `O(N)` unfreed `CompactedRegion` heaps alongside the gate's loaded library environment.

For single-executable projects, in-process `Execution.Read.check` is sufficient. For multi-executable projects, keep peak executable-heap memory `O(1)` by isolating each `importModules` call in a sequential short-lived child process supplied by the gate's own `IO` driver, using the library's proved worker protocol (`LeanIntent/Execution/Worker.lean`) and `IO` entry points (`LeanIntent/Execution/Read.lean`) so the gate writes no custom serialization, target selection, or response validation:

- **Per-executable isolation from `MetaM` (`checkWith` / `checkStrictWith`):** pass `LeanIntent.Execution.Read.inspectVia runExeWorker` as the inspector callback, where `runExeWorker : String → IO String` pipes the request payload to a short-lived child process that runs `Lean.initSearchPath (← Lean.findSysroot)` followed by `LeanIntent.Execution.Read.runExecutableWorker`. Peak executable heap stays `O(1)` (one executable at a time) beside the caller's loaded library environment.
- **Full two-phase isolation (`checkIsolated` / `checkStrictIsolated`, or `readInputs` + `checkInputsWith` / `checkStrictInputsWith`):** the parent process never calls `importModules` at all. Phase 1 runs in a single child process (`decodeModules` -> `enableInitializersExecution` + `importModules ... (loadExts := true)` -> `readInputs` -> `encodeInputs`, optionally alongside `Confirmation.Read.check`, `Implementation.Read.check`, and `Required.Read.check`) and exits, reclaiming the library `CompactedRegion`s before Phase 2 starts. Phase 2 then runs `checkInputsWith inputs exes (inspectVia runExeWorker)` (or `checkStrictInputsWith inputs exes (inspectVia runExeWorker) (exempt := ...)`), spawning one sequential `runExecutableWorker` child process per executable (`checkIsolated` / `checkStrictIsolated` orchestrates both phases together from `runModWorker` and `runExeWorker`). Peak `importModules` heap memory is bounded by `max(library heap, max_i executable_i heap)`.
- **Wire safety and validation:** all payloads (`encodeModules`/`decodeModules`, `encodeInputs`/`decodeInputs`, `encodeRequest`/`decodeRequest`, `encodeExecutable`/`decodeExecutable`) use `LeanIntent.Codec` with distinct versioned headers (`lean-intent-exec-*-v1`) and lossless structural `Lean.Name` encoding (avoiding Lean's lossy string-based `ToJson Name`/`FromJson Name`), proved canonical and injective (`decodeWith_eq_ok_iff`, `encodeWith_injective`). Each worker response is checked by `validateResponse` and `finish` / `finishStrict` (`validateResponse_eq_ok_iff`, `finish_eq_ok_iff`, `finishStrict_eq_ok_iff`, `Read.executableIn_valid`), refusing mismatched names or root modules, reached entries when `entry = false`, unrequested constants, and wrong executable counts.

A compiled multi-executable gate isolates both phases in one binary with a small `IO.Process.spawn` transport helper:

```lean
import Lake
import Lake.Load.Package
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read

open Lean

def runWorker (flag : String) (payload : String) : IO String := do
  let app ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := app.toString, args := #[flag],
    stdin := .piped, stdout := .piped, stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr payload
  stdin.flush
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  unless code == 0 do
    let detail := stderr.trimAscii.toString
    throw <| IO.userError (if detail.isEmpty then stdout.trimAscii.toString else detail)
  return stdout

unsafe def runModulesWorker : IO Unit := do
  let mods ← IO.ofExcept (LeanIntent.Execution.decodeModules (← (← IO.getStdin).readToEnd))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map ({ module := · })) {} (loadExts := true)
  let (inputs, _) ← (LeanIntent.Execution.Read.readInputs mods.toArray).toIO
    { fileName := "<gate>", fileMap := default } { env }
  IO.print (LeanIntent.Execution.encodeInputs inputs)

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--worker-modules"] => runModulesWorker; return 0
  | ["--worker-executable"] =>
    initSearchPath (← findSysroot)
    LeanIntent.Execution.Read.runExecutableWorker
    return 0
  | [] =>
    let mods := #[`MyProject.Deliverables, `MyProject.Implementations, `MyProject.Runs]
    let exes := LeanIntent.Execution.lakeExecutables (← projectPackage)
    let run ← LeanIntent.Execution.Read.checkIsolated mods exes
      (runWorker "--worker-modules") (runWorker "--worker-executable")
    unless run.findings.isEmpty do
      throw <| IO.userError s!"the executables do not run what they claim: {repr run.findings}"
    return 0
  | _ => IO.eprintln "usage: gate"; return 2
```

When writing a script run under `lake env lean --run` instead of a compiled binary, `runWorker` invokes `lean --run <script> <flag>` in place of `IO.appPath`, and the `--worker-executable` branch still calls `initSearchPath (← findSysroot)` before invoking `LeanIntent.Execution.Read.runExecutableWorker`.

## Worked examples

- [`LeanIntentExamples/Execution.lean`](../LeanIntentExamples/Execution.lean): the sorting deliverable of [the implementation check's example](implementation.md#worked-examples), claimed to be run by an executable `sorter` (`sorterRuns`); the decision, given what the build shows, finds nothing when `sorter`'s `main` reaches the program and lists it as reached, and refuses by name an entry point that does not reach it, an executable with no entry point, a claim naming an executable the project does not declare, a claim tied to no deliverable, a claim of a deliverable with no implementation, and a project with no deliverable; a claim of the deliverable while it awaits its implementation passes and is listed as awaiting, not reached; with no claim, or no executable, the deliverable is listed as run by none under default mode; under strict mode (`strictFindings`), `strict_runs` passes when every executable and deliverable is claimed and computable, while `strict_idle_refused`, `strict_notRun_refused`, `strict_library_refused`, and `strict_noncomputable_refused` refuse idle executables, unrun deliverables, and noncomputable subjects by name; and with a closed non-deliverable allowlist, `strict_exempt_runs` accepts an allowlisted tool executable with an entry point and leaves `strictReport.idle` empty, and `strict_exempt_noEntryPoint_refused`, `strict_exempt_unknown_refused`, `strict_exempt_duplicate_refused`, and `strict_exempt_claimed_refused` refuse missing entry points on exempt executables, unknown/stale exemptions, duplicate exemptions, and exemptions contradicted by a `Runs` claim. Over literal names, it states which compiled declarations the reader counts as an implementation `c`'s code: reduce-arity's copy `c._redArg`, and its copy `c._redArg._redArg`, but not the closed terms `c._closed_0` and `c._redArg._closed_0`, a constant named `c._redArg`, `f._at_.c.spec_0`, a specialization of `f` made inside `c`, the specializations `c._at_.main.spec_0` and `c._at_.main.spec_0._redArg` of `c` itself, or the lifted lambda `c._lam_0`. A worked example holds no build, so the reader is not run by it.

## What is trusted

- That the IR the build stored for each declaration is the IR it emitted as C, both written by the same `lean` run, and that the C compiler and Lean's runtime run that code.
- That a declaration's code calls only declarations of modules its own imports reach, on which pruning rests (`reaches_prune_iff` takes it as a hypothesis): Lean compiles a module in the environment of what it imports and what it declared before, and stores the declarations the compiler makes in that module's IR.
- That a declaration the environment holds no constant of, named as reduce-arity names its copy of a declaration (that declaration's name followed by `_redArg`), is that copy, read from Lean v4.37.1's source (`Lean/Compiler/LCNF/ReduceArity.lean` line 172, the one place in Lean's source that makes such a name), and to be read again at each upgrade of the toolchain. No other name is relied on: every other declaration the compiler makes is refused, and a constant of the project is never counted for another.
- That reaching is what is meant by running. A `main` that reaches the implementation can still choose at run time not to call it, such as in a branch its input never takes; code that the program runs before `main`, such as module initializers, is not read, so an implementation reached only through one is refused; and the compiled code of the implementation itself is trusted to compute its definition, as [the implementation check](implementation.md#what-is-trusted) states, including the code in another language of an implementation marked `extern` (one that `implemented_by` replaces is refused, as above).
- That the executables given to `Execution.Read` are the project's, each with the root module Lake builds it from. `lakeExecutables` reads them from the package a gate loads with Lake's loader; a claim naming an executable the check is not given is refused, so an executable left out can only make claims fail, while one given with the wrong root module would be read in another program's environment. An executable built by a custom Lake target rather than `lean_exe` is not read, so a claim naming it is refused.
- That any non-empty closed allowlist (`exempt`) passed to strict mode names only genuine non-deliverable internal/tool executables of the package. When strict mode passes (`strictFindings ... exempt = []`), the library proves that every entry in `exempt` exists in `es`, has `e.entry = true` (which `Read.executableIn` sets from ``s.contains `main``), appears once, and is claimed by no `Runs` declaration, and that every non-exempt executable in `es` and every deliverable in `ds` has a `Runs` claim (`strictFindingsWith_eq_nil_iff`, `exists_nonExempt_of_strict`), while deciding which executables are internal tools rather than deliverable-running executables belongs to the project's gate configuration and owner review.
- That the modules given are all the project's, as for the other readers: a claim in a module left out is not read, so its deliverable is reported as run by no executable.
- That when a gate isolates Phase 1 (`readInputs`) or Phase 2 (`runExecutableWorker`) in child OS processes via `checkWith`, `checkInputsWith`, or `checkIsolated` (and their `Strict` variants), the caller's transport spawns the intended worker against the same built artifacts and `LEAN_PATH` and returns its unmodified stdout (while wire encoding, framing, response identity, and target membership are checked by `LeanIntent.Execution.Worker`).
- That every declaration the reader reads was checked by Lean's kernel, and the kernel's reduction, as [the implementation check](implementation.md#what-is-trusted) states.
