# Lean Intent Specification

This document is the authoritative specification for `rbeauchamp/lean-intent`: the intent-first workflow, owner-vs-agent authority split, feature overview, turnkey CLI reference, toolchain compatibility and upgrade notes, Lean `module`-file import rules, repository layout, Trusted Computing Base, and verification checks. See [`README.md`](README.md) for quick installation and starter usage.

## Intent-first workflow

<figure>
<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/intent-first-workflow-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/intent-first-workflow-light.svg">
    <img alt="How Lean Intent settles specifications before coding: 1. Describe What You Want splits into 2. Stress-Test the Spec (proves non-triviality and catches weak or vacuous specs) and 3. Blind Second Reading (independent model session exposing hidden ambiguities), converging at 4. Compare and Confirm in Plain English, then 5. Build and Prove Code Against Confirmed Intent." src="docs/assets/intent-first-workflow-light.svg" width="680" height="520">
  </picture>
</p>
<figcaption>

*How Lean Intent settles specifications before coding: stress-testing the spec, comparing an independent blind reading, checking a plain-English restatement with honest attribution (without blocking on mandatory owner sign-off), and proving implementation code against the record (full stage details, obligations, and trust boundary follow below).*

</figcaption>
</figure>

| Stage / Artifact | Purpose | Owned / Checked by | Details |
|---|---|---|---|
| 1. Intent capture | Turn an owner's words into a clear specification brief | [`capture-intent`](skills/capture-intent/SKILL.md) | [The method](#the-method) |
| 2. Intent record & adequacy obligations | Declare `IntentRecord`; `O1` holds by construction, prove `O2`, `O2Run` (required before implementation for any subject that can refuse; otherwise proved here when exhibited or deferred to stage 5), `O3`, `O4`, `O5`, and degenerate-subject verdicts (`Verdicts`, `MachineVerdicts` for `Type 1` machines, `BehaviourVerdicts` / `StructureVerdicts` for further higher-universe shapes, or the interim check in `intent-first` for types covered by none) | [`intent-first`](skills/intent-first/SKILL.md), Lean kernel | [Proving obligations](#proving-obligations-and-selective-imports), [the intent record](docs/intent-record.md), [obligations](docs/obligations.md), [machines](docs/machines.md), [higher-universe subjects](docs/higher-universes.md) |
| 3. Blind formalization & comparison | Independently formalize the owner's raw words in a fresh isolated session with no access to the first record, account, or reasoning; compare both readings in theorems—proving each implication direction (`Meets`) or exhibiting a counterexample, or comparing verdicts on concrete cases—and surface any unresolved differences before implementation | [`intent-first`](skills/intent-first/SKILL.md), Lean kernel | [The method](#the-method), [`intent-first`](skills/intent-first/SKILL.md) |
| 4. Rendering, restatement check & attribution | Render the record, definitions, and settlement statuses in plain English, check consequences against existing mission/docs/prior direction without blocking on mandatory owner sign-off (escalating only genuine intent ambiguity, irreversible boundaries, or weakened guarantees or kept owner requirements), and record honest attribution via Git/ADRs or, optionally, through an in-Lean `OwnersLog` checked by `Trace` and `Confirmation` | `LeanIntent.Render` (always); `LeanIntent.Trace`, `LeanIntent.Confirmation` (opt-in) | [The owner and the agents](#the-owner-and-the-agents), [rendering](docs/rendering.md), [`docs/confirmation.md`](docs/confirmation.md) |
| 5. Implementation & refinement | Write the implementation and prove it meets the record through the refinement link (`Refines`, `Refines.meets`, `fulfils`, `Implementation`, `ImplementationVia`, with `Refines.o2Run`, `Implementation.o2Run`, or `ImplementationVia.o2Run` supplying `O2Run` only for permitted deferrals—never replacing stage 2's pre-implementation `O2Run` proof for a subject that can refuse) | `LeanIntent.Refinement`, `LeanIntent.Implementation`, Lean kernel | [Proving obligations](#proving-obligations-and-selective-imports), [refinement](docs/refinement.md), [implementation](docs/implementation.md) |
| 6. Repository verification | Enforce axioms, `module` files, `IMPORTS`, `CODES`, `NO-COMMENTS`, Regula, `LOADED`/`READERS`, and zero tests | [`tools/check.lean`](tools/check.lean) | [Checks](#checks) |

## The owner and the agents

The method divides work between a project's owner and its agents:

- **Authority split:** agents act directly from existing mission, docs, and prior direction without blocking building, proving, or merging on mandatory owner confirmation of a plain-English restatement, keep attribution strictly honest (separating owner-stated requirements from agent-derived specs and decisions recorded as *decided on the owner's behalf*), and ask the owner **only** when intent is genuinely ambiguous (a real fork unsettled by mission/docs/prior direction) or when an action crosses the 2-rule permanent floor (un-revertible real-world/external/destructive/leak/blind-eval doors, or weakening verification, formal proof, security guarantees, or a kept owner requirement). [`capture-intent`](skills/capture-intent/SKILL.md) states that division in its section on questions, consequences, and unequal minds, and [`intent-first`](skills/intent-first/SKILL.md) applies it to intent records.
- **Parts of a record:** preconditions on inputs and facts about the world the record relies on are its **domain hypotheses**; postconditions on outcomes and mission results are its **properties**; and its plain-English restatement is its **rendering**.
- **Owners' log and authority tracing (optional in-Lean provenance):** for projects opting into machine-checked in-Lean confirmation provenance alongside Git/ADR review, each answer statement in the owners' log ([`docs/owners-log.md`](docs/owners-log.md)) names who gave it—a principal acting as owner or one acting under the delegation it names—and `LeanIntent.Trace` decides whether that delegation traces back to a declared owner. **Hard ban on synthetic owner attribution:** no agent or contributor may ever create, edit, summarize, paraphrase, carry forward onto a changed `revisionText`, or re-date an owner-attributed `OwnersLog` quote (`by <owner>` / `as owner`) or `Restatement.confirmed <owner>` / `Settled.answered (.owner <owner>)` claim to satisfy `Confirmation.Read.check`; changing `revisionText` under an opted-in `OwnersLog` requires honest recording under an existing covering delegation (with `Restatement.unconfirmed` and `Settled.answered (.onBehalf ...)`), genuine human owner re-confirmation when actually given, or retiring `OwnersLog` to the `v0.7.0` opt-in Git/ADR default.
- **Answers, attribution, and confirmation (optional in-Lean provenance):** `LeanIntent.Answer` keeps answers against revisions without naming an author; `LeanIntent.Attributed` pairs each answer with who gave it; and `LeanIntent.Confirmation` ties both that attribution and what a record says of who settled each item to the owners' log and to the revision each applies to ([`docs/confirmation.md`](docs/confirmation.md)). Projects that track human decisions through Git, `MISSION.md`, and ADRs can omit `OwnersLog` and still enforce every core adequacy, blind-reading, and linkage gate.
- **Settlement statuses:** a rendered record shows who settled each item as the record holds it—confirmed by the owner, derived from what the owner confirmed, decided on the owner's behalf, left to the owner as a fork, or not settled ([who settled each thing](docs/who-settled.md)).

## The method

The method this library serves, intent-first, ships with it as two agent skills under [`skills/`](skills/) (bundled in [`plugin.json`](plugin.json) for one-command Antigravity installation), used in this order:

1. [`capture-intent`](skills/capture-intent/SKILL.md) turns an owner's words into an account of what is wanted that another agent can act on, for any project and any receiver. It is the method's first stage.
2. [`intent-first`](skills/intent-first/SKILL.md) carries one deliverable of a Lean project from that account to an intent record written with this library, proved adequate, independently formalized a second time blind and compared against the first record (proving each implication direction or exhibiting differences, or comparing verdicts on concrete cases), checked against a plain-English restatement grounded in existing mission, docs, and prior direction (asking the owner only on genuine intent ambiguity, irreversible boundaries, or weakened guarantees or kept owner requirements), and then to code proved against the record.

Give your coding agent both: Antigravity loads both skills directly via [`plugin.json`](plugin.json); an agent that loads skills from a directory takes each skill's whole folder, its `references/` included; and one that does not reads each `SKILL.md`, which names the reference files beside it that it uses.

To apply the same specification-adequacy and blind-reading discipline when auditing an external Lean 4 repository read-only—without modifying upstream files, adding `lean-intent` as a dependency, or matching `lean-intent`'s pinned Lean toolchain—see [Auditing external Lean specifications](docs/auditing-external-specs.md).

## Features

- Each feature of the library has a document of its own in [`docs/`](docs/): what the feature gives, the modules that hold it, what of it is complete, what it establishes, its worked examples, and what it trusts. Start with [the intent record](docs/intent-record.md).
- Every claim the library makes about itself is a theorem Lean's kernel checks, resting only on Lean's own axioms, except the assumptions [What is trusted](#what-is-trusted) lists (below and in each feature's document).
- The repository has no tests.
- Work not yet built is each a separate issue of this repository, and a feature's document names those that extend it.

### Proving obligations and selective imports

Write the intent record for one function before its code:

```lean
import LeanIntent.Obligations
import LeanIntent.Degenerate
open LeanIntent

def Sorted (l : List Int) : Prop := l.Pairwise (· ≤ ·)

def sorting : IntentRecord (List Int → List Int) where
  shape := .function _ _
  dom := []
  props := [⟨"sorted", fun f => ∀ l, Sorted (f l)⟩, ⟨"rearranges", fun f => ∀ l, (f l).Perm l⟩]
  vocab := [⟨"Sorted", List Int, Sorted⟩, ⟨"Perm", List Int × List Int, fun p => p.1.Perm p.2⟩]
```

Next, prove the record adequate and prove implementation fulfillment:

- **Obligations:** prove `O2 sorting`, `O2Run sorting`, `O3 sorting`, `O4 sorting`, and `O5 sorting .eq`. Each `Oi r` is the conjunction of the goals its former computes (`o2 r` and the rest), and `oi_correct` turns it into the intended proposition (usually the easier form to prove). `O1` holds of every record by construction (`o1_wellTyped`).
- **Degenerate verdicts:** state and prove `Verdicts sorting [false, false]`—neither the function returning the empty list nor the identity meets the corrected record.
- **Worked example:** [`LeanIntentExamples/Sorting.lean`](LeanIntentExamples/Sorting.lean) completes all of these proofs and then proves an implementation fulfills the record through the refinement link.
- **Selective imports:** there is no module that imports all others; a project imports the modules whose declarations it uses, which each feature's document names.

## Turnkey CLI Reference

`lean-intent` ships an optional turnkey CLI (`LeanIntentCLI/`, built as `[[lean_exe]] name = "lean-intent"`, paired with the POSIX launcher [`scripts/lean-intent.sh`](scripts/lean-intent.sh)) so downstream projects can initialize starter specs, render restatements, emit owner-log answer statements, and run the full post-build gate without hand-writing a custom Lean driver.

- **Invocation:** From any Lake project requiring `lean-intent`, run `lake exe lean-intent <subcommand>` (or `lake exe lean-intent/lean-intent <subcommand>` to disambiguate if another package defines an executable of the same name). From a checkout of `lean-intent` (or before adding `lean-intent` to a parent `lakefile.toml`), run `./scripts/lean-intent.sh <subcommand>`, which prefers a prebuilt `.lake/build/bin/lean-intent`, falls back to `lean-intent` on `PATH`, and otherwise builds `lake build --wfail lean-intent`.
- **Pure-library separation:** `LeanIntentCLI` is declared strictly outside `defaultTargets` in [`lakefile.toml`](lakefile.toml) and sits outside pure `LeanIntent`'s `PROCESS`, `CODES`, `REGULA`, and `READERS` boundary so it can invoke `lake` and spawn isolated execution workers, while still being audited by `LAKE-CONFIG`, `LEAN-BUILD`, `LEAN-MODULE`, `IMPORTS`, `AXIOMS`, `LOADED`, `NO-COMMENTS`, and `--list-forbidden-tests` (alias `--tests`) ([ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md), [ADR-0003](docs/adr/0003-runtime-process-audit-and-exemptions.md), [ADR-0009](docs/adr/0009-environment-extension-loading-and-reader-guards.md)). Downstream projects that import only `LeanIntent.*` never build or link `LeanIntentCLI`, and published OCI packages package only `LeanIntent`.

```text
lean-intent init [--isolated] [--with-owners-log] [--dir <path>] [--spec-lib <Lib>] [--project <id>] [--owner <id>] [--rev <tag>] [--force]
lean-intent check [--dir <path>] [--lib <Lib>...] [--parent <path>] [--exclude-module <Mod>...] [--exclude-decl <Decl>...] [--strict] [--no-awaiting] [--require-confirmation] [--exempt <Exe>...]
lean-intent render <Decl> [--dir <path>] [--lib <Lib>...] [--module <Mod>...] [--exact] [--checked]
lean-intent answer --deliverable <Decl> --target <restatement|consequence:NAME> --project <id> --id <id> --date <YYYY-MM-DD> (--words <text> | --ref <location>) --by <principal> [--delegation <id>] --verdict <confirmed|declined> [--dir <path>] [--lib <Lib>...] [--module <Mod>...]
lean-intent --version | --help
```

- **`init`**: Scaffolds a lightweight starter specification module (`<SpecLib>/Starter.lean` proving `O2`, `O2Run`, `O3`, `O4`, `O5 .eq`, and `Verdicts [false, false]` and declaring `Explanation` with `Restatement.unconfirmed`, `Deliverable`, `AwaitingImplementation`, and `Required` with zero `OwnersLog` boilerplate, so `init` → `lake build --wfail` → `check` passes out of the box for repositories tracking owner decisions through Git and ADRs; `--spec-lib` must be a single Lean module segment starting with an ASCII letter per `LeanIntent.Required.isPart`, defaulting to `Specification`). Passing `--with-owners-log` additionally scaffolds an `OwnersLog` declaration (and `--owner <id>` requires `--with-owners-log`). Passing `--isolated` creates a self-contained Lake package (default directory `specification/`, writing `lean-toolchain`, `.gitignore`, `lakefile.toml`, and `<SpecLib>/Starter.lean`, automatically linking a parent Lake package via `lakefile.lean`-before-`lakefile.toml` precedence when present) so the main project needs no `lean-intent` dependency. Refuses unnormalized `--dir` paths (empty, NUL, `//`, or empty/`.`/`..` segments other than standalone `.` or `/`), symlinked or non-regular ancestor/target directories or files, and overwriting existing regular files without `--force`.
- **`check`**: Loads the workspace using Lake's `lakefile.lean`-before-`lakefile.toml` precedence, discovers built modules via `lake query`, loads them with `enableInitializersExecution` and `importModules ... (loadExts := true)`, and runs up to seven post-build gates in one command—optional `Cone.requireIndependent` (when `--exclude-module` / `--exclude-decl` is passed), conditional `CodeAudit.audit` over every constant declared in the built modules (when `LeanIntent.Ty.Stands` is imported), opt-in `Confirmation.Read.check` (run automatically whenever at least one `LeanIntent.OwnersLog` declaration exists in the built modules **or** `--require-confirmation` is passed; skipped cleanly when neither holds, reporting `confirmation=skipped ... (no OwnersLog; pass --require-confirmation to enforce)` in the summary line), and always-on `Implementation.Read.check`, `Required.Read.check` (passing `Required.lakePackageId specPkg`, i.e., `specPkg.id?`, so declarations from other imported Lake packages are passed over cleanly via `modPkgExt` while current-package and unpackaged modules stay strictly fail-closed against `built`, with `--no-awaiting` additionally rejecting pending `AwaitingImplementation` entries and deferred `O2Run` entries), bounded-memory worker-isolated `Execution.Read.checkWith` / `checkStrictWith` (invoking `lean-intent --internal-worker-executable` per executable target discovered via `Execution.lakeExecutables`, with `--strict` and optional repeatable `--exempt <Exe>` in strict mode, and `--parent <path>` when executables live in the parent Lake package), and standard-axiom auditing (`propext`, `Classical.choice`, `Quot.sound`, refusing declared axioms) across every built constant. When `Confirmation.Read.check` is skipped, `lean-intent check` does not audit `Explanation` settlement claims (`Restatement.confirmed`, `Settled.answered`, `Settled.derived`), `Deliverable.answers` log backing, or `undeclared` standalone `Explanation`/`Attributed` declarations; repositories enforcing in-Lean confirmation provenance in CI must pass `--require-confirmation` so removing or moving `OwnersLog` out of built modules cannot silently disable the check. Prints a single summary line and exits `0` on zero findings, prints prefixed findings or errors to stderr and exits `1` on findings or runtime failures, and exits `2` on invalid CLI arguments.
- **`render`**: Prints the plain-language rendering of an `Explanation` declaration (`--exact` for closed exact notation), or — when `--checked` is passed (mutually exclusive with `--exact`) — takes a `Deliverable` declaration and invokes `Confirmation.Read.renderChecked` over the built modules.
- **`answer`**: Emits the exact committed `OwnersLog` statement text via `Confirmation.Read.answerStatement` (formatted by `Statement.print`, proved to round-trip with `Statement.parse` by `Statement.parse_print`), ready to append to the project's `OwnersLog`.

## Toolchain compatibility and upgrading

The library depends on nothing beyond Lean's own libraries and builds on the Lean release named in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.37.1`).

> [!NOTE]
> A project still on Lean `v4.36.0` pins the last commit on `main` built for `v4.36.0` (`rev = "07253e2b95d84c8740343e4323b1775dac769c6d"`, or release tag `v0.8.0`) until it upgrades; a project still on Lean `v4.35.0` pins `rev = "58608794f9fee126f296da1de21e3afb1fb33c1e"`.

### Upgrading from `import LeanIntent`

Earlier versions shipped two umbrella modules, `LeanIntent` and `LeanIntentExamples`, that only imported the others (`LeanIntent` imported all except those of the rendering). They are removed because a module that imports every other is a central list that every feature edits; projects that wrote `import LeanIntent` now import the specific modules whose declarations they use.

- **Fresh clone:** refuses `import LeanIntent` immediately, because Lean reports that the object file of module `LeanIntent` does not exist.
- **Existing build directory:** a `.lake` build directory made before upgrading still holds `LeanIntent.olean`, and Lake (for which `LeanIntent` is no longer a module of the package) neither rebuilds nor removes it—so Lean would keep importing the stale `.olean`, and through it the older modules, without error.
- **Required cleanup:** delete `lean-intent`'s build directory when upgrading (in a project that requires it, `.lake/packages/lean-intent/.lake`) and build again.

## Module files

Every Lean file of the library is a `module` file, so a `module` file of a project can import each of the library's modules; Lean refuses a `module` file's import of a file that is not one. A file that is not a `module` file imports them as before, and sees every body, as it did. `tools/check.lean` refuses any tracked Lean file that is not a `module` file (its rule `LEAN-MODULE`).

What a `module` file that imports the library sees of a declaration is stated at the declaration:

- **Public by default:** every declaration is public except those marked `private`.
- **Programs are not exposed:** a definition whose type is in one of Lean's monads for elaboration or I/O (`MetaM`, `CoreM`, `TermElabM`, `CommandElabM`, `IO`) is not exposed—namely the post-build readers (`LeanIntent.Confirmation.Read`, `LeanIntent.Implementation.Read`, `LeanIntent.Execution.Read`, `LeanIntent.Required.Read`), the stateless import wrapper (`LeanIntent.Imported`), the rendering, the audit of declared types' codes, and the deriving handlers:
  - A project calls them, and each monadic program handed an `Environment` begins with the library's guard (`LeanIntent.asking` or `LeanIntent.askingIn`, in `LeanIntent/Loaded.lean`), throwing before querying Lean when environment extension state is not loaded (such as an environment imported with Lean's default `importModules`).
  - A `module` file that imports the library without `import all` cannot unfold one; proofs about a program (such as `LeanIntent.CodeAudit.isCarrier_eq`) live in the module that declares it.
- **Exposed definitions and instances:** every other definition carries `@[expose]` so an importer can unfold the theory definitions and functions referenced by theorems. Lean itself exposes an `abbrev` and an `instance`. Where the library derives an instance reduced by proofs (`DecidableEq`, `BEq`, `Inhabited`), the `deriving` clause exposes it (`deriving @[expose] DecidableEq`), while derived `Repr` instances are not exposed. A theorem gives only its statement.
- **`meta` separation for elaboration and runtime:** what Lean runs during elaboration is marked `meta`—the macro `chars!`, the handler registrations (`LeanIntent.Declared`, `LeanIntent.MachineDeclared`, `LeanIntent.BehaviourDeclared`, and `LeanIntent.StructureDeclared`), and the rendering commands (`LeanIntent.Render`). Because those programs also run after a build as ordinary programs, and a `meta` declaration can be called only by one marked `meta`, their non-`meta` implementations live in `LeanIntent.Declared.Handler`, `LeanIntent.MachineDeclared.Handler`, `LeanIntent.BehaviourDeclared.Handler`, `LeanIntent.StructureDeclared.Handler`, and `LeanIntent.Render.Text`, which the registering modules import with `meta` as well.
- **`deriving LeanIntent.HasCode`:** writes exposed code and isomorphism definitions in the project's module:
  - If the derived type is not public (`private`, or not marked `public` outside a `public section`), the generated code and isomorphism are private too, and statements and proofs reduce them just like a public type's.
  - For a non-public derived type, what Lean compiles of its generated code and isomorphism at `v4.37.1` depends on whether public scope holds `LeanIntent.Codes` (via a `public import` of the library or a module publicly importing it, as a file deriving a public type's code must): when absent, Lean compiles all of it; when present, Lean omits compiling the isomorphism and instance (because Lean's compiler refuses a `module` file's program whose type reads differently in public scope).
  - The handler leaves what the compiler refuses without compiled code, so in that case no program can run the isomorphism, and any definition computing with or holding such a type's code must be marked `noncomputable` (Lean names the missing instance when omitted).
  - Deriving a public type and a non-public type in one command is refused, since Lean would make the public type's code private too.
- **`deriving LeanIntent.CoveredMachine`, `LeanIntent.CoveredBehaviour`, and `LeanIntent.CoveredStructure`:** write exposed standalone projection definitions, readings/isomorphisms/predicates, and instances in the project's module so an importing `module` file reduces them without `import all`:
  - If the structure is not public, they are private and Lean exports no instance whose name is private, so the structure is covered in its own module only; the handlers write them as a `noncomputable section` does, leaving refused definitions without compiled code while statements and proofs reduce them all the same ([`LeanIntentExamples/Machines.lean`](LeanIntentExamples/Machines.lean), [`LeanIntentExamples/HigherUniverses.lean`](LeanIntentExamples/HigherUniverses.lean)).
  - Deriving a public structure and a non-public structure in one command is refused, as for `HasCode`.

The package sets none of Lake's options `requiresModuleSystem`, `allowNonModules`, and `allowImportAll`:

- Setting `requiresModuleSystem` would warn downstream non-`module` importers, breaking builds with warnings as errors.
- `allowImportAll` would allow another package to `import all` a module's private scope. Lake at `v4.37.1` does not check it (the check is commented out in `Lake/Build/Module.lean`), so nothing refuses `import all` of a library module; downstream proofs rest solely on what the library states and exposes as long as downstream files write no such import.

Four things a downstream `module` file does itself (the first two due to what Lean's libraries expose at `v4.37.1`, the fourth due to cross-module unfolding equation generation):

1. **`import all` of a Lean module where a proof reduces a Lean function whose body Lean does not expose:** the case most projects meet is deciding equality of declared-type codes, which compares names with `Lean.Name.beq` (not exposed by `Init.Prelude`), so proofs by reduction over declared-type codes (such as degenerate and trivial-witness verdicts) write `import all Init.Prelude`. [`LeanIntentExamples/Declared.lean`](LeanIntentExamples/Declared.lean) does, and [`LeanIntentExamples/Cone.lean`](LeanIntentExamples/Cone.lean) shows the same for unexposed functions of `Lean.Data.Name`, `Lean.PrivateName`, and `Lean.Declaration`; Lean names the function it could not unfold in its error.
2. **`:= by rfl` instead of `:= rfl`:** needed where a proof relies on such an `import all`, because Lean checks `:= rfl` in the module's public scope, which `import all` does not reach.
3. **Second `meta import` when running a library program:** Lean loads compiled code of an imported module only when imported with `meta`. Files running a library program during elaboration (such as `run_meta`) write `meta import` beside `import` (Lean's error names the missing import); `lean --run` scripts do the same and mark `public def main` since `module` declarations are private by default ([`tools/codes.lean`](tools/codes.lean) does both for `LeanIntent.CodeAudit`). Without `meta import`, Lean reports missing native implementation for the first program called.
4. **`public import` of imported recursive definitions:** when rendering a record or running `LeanIntent.Confirmation.Read` whose meaning reaches an imported recursive definition, import that definition's module (or a module publicly re-exporting it, such as the record's module) with `public import`:
   - In a `module` file, `Lean.Meta.getUnfoldEqnFor?` checks whether a definition's body is exposed in the current module's public scope (`Environment.hasExposedBody`), so a plain `import` (or `import all` without `public`) yields no unfolding equation for an imported well-founded recursive definition and names a structurally recursive definition's unfolding equation privately to the importing module.
   - `LeanIntent.Render.unfoldEqn` ([`LeanIntent/Render/Text.lean`](LeanIntent/Render/Text.lean)) therefore refuses any imported recursive definition whose module is imported without `public` and names `public import` of that module as the direct remedy (publicly importing a record's module works when it re-exports the definition's module).
   - Together with `definitions` and `declSection`, it also catches imported non-exposed recursive definitions exported as `.axiomInfo` (`wasOriginallyDefn`, `isRecursiveDefinition`), distinguishing missing `@[expose]` in the defining module from missing `public import`.
   - Non-`module` files and `Lean.importModules` at its default `.private` import level are unaffected.

## Adding a feature

- **Disjoint module layout:** place new pure library modules under `LeanIntent/`, worked examples under `LeanIntentExamples/`, thin CLI modules under `LeanIntentCLI/` (strictly outside `defaultTargets`), and documentation under `docs/`.
- **Automatic glob discovery:** [`lakefile.toml`](lakefile.toml) selects each library's modules by a glob over its directory rather than by a list; `tools/check.lean` builds and audits every one and refuses any tracked library or CLI file that its library target omits; and neither `README.md` nor `SPEC.md` lists individual features—so two features in different modules edit no line in common.
- **Module and comment standards:** each added Lean file must be a `module` file (per [Module files](#module-files)) and carry zero Lean comments (`NO-COMMENTS`, [ADR-0004](docs/adr/0004-ratcheted-ban-on-lean-comments.md)); non-obvious architectural decisions belong in `docs/` or [`docs/adr/`](docs/adr/README.md).
- **Worked examples policy:**
  - Extend an existing worked example from a separate file (as `LeanIntentExamples/Answers.lean` imports the sorting records) rather than editing the existing example file.
  - Worked examples show how a record is written and used and never pin what a function returns for chosen inputs (which the feature's module states over every input).
  - The exceptions are the owners' log's example text (showing the grammar's committed format) and accept/refuse witnesses for decisions (as in `LeanIntentExamples/Trace.lean` and `LeanIntentExamples/Confirmation.lean`, showing what the decision names).

## What is trusted

- Lean, its kernel, and its three axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Correspondence between a record (`props`, `dom`, `vocab`, `shape`) and what the owner meant—the one link no proof reaches, audited by blind formalization comparison and plain-English restatement checking via `LeanIntent.Render` against existing mission/docs/prior direction, with genuine intent ambiguity, irreversible boundaries, or weakened guarantees or kept owner requirements escalated to the owner (tracked with honest attribution through Git/ADRs by default, or optionally audited in Lean through the opt-in `OwnersLog` / `Confirmation` layer):
  - `LeanIntent.Answers` keeps those answers alongside decisions the agents make on the owner's behalf.
  - `LeanIntent.Trace` decides whether an answer in the owners' log has authority tracing back to a declared owner.
  - `LeanIntent.Confirmation` decides whether a deliverable's stored answers and statuses agree with the log and confirm its current revision; when a project omits `OwnersLog` and runs `lean-intent check` without `--require-confirmation`, `Confirmation.Read.check` is skipped and review of Git/ADRs governs confirmation custody (see [`docs/confirmation.md`](docs/confirmation.md#what-is-trusted)).
- When invoked, the optional turnkey CLI (`LeanIntentCLI/` / `lean-intent` executable) and its POSIX launcher ([`scripts/lean-intent.sh`](scripts/lean-intent.sh)) live outside pure `LeanIntent`'s `PROCESS` and `REGULA` boundary, spawn `lake` and isolated execution workers, and call `enableInitializersExecution` + `importModules ... (loadExts := true)` on user project modules (trusting that imported project `initialize` declarations do not subvert the run; [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md), [ADR-0003](docs/adr/0003-runtime-process-audit-and-exemptions.md), [ADR-0009](docs/adr/0009-environment-extension-loading-and-reader-guards.md)). Projects importing only `LeanIntent.*` do not depend on `LeanIntentCLI`.
- What each feature's document lists under its own *What is trusted*.

## Checks

[`tools/check.lean`](tools/check.lean) is the repository's single check program:

```sh
lean --run tools/check.lean
lean --run tools/check.lean --list-forbidden-tests
agy plugin validate --strict .
sh -n scripts/lean-intent.sh && shellcheck scripts/lean-intent.sh
```

| Rule / Mode | What it checks and enforces | Spec / Pin |
|---|---|---|
| `LAKE-CONFIG` | Refuses `lakefile.lean`, any `lakefile.toml` that requires another package or sets disallowed keys outside the closed `name`/`defaultTargets`/`leanOptions`/`lean_lib`/`lean_exe` allowlists, and omitting or altering the sole `lean_exe` (`lean-intent`, `root = "LeanIntentCLI.Main"`, `supportInterpreter = true`) | [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md) |
| `LEAN-BUILD` | Refuses duplicate/empty targets, unselected tracked library/CLI files, `LeanIntentCLI` in `defaultTargets`, omitted pure library targets from `defaultTargets`, or selected modules whose files Git's index omits; builds every pure library module (`LeanIntent/`, `LeanIntentExamples/`), every `LeanIntentCLI/` module, and the `lean-intent` executable with warnings as errors (`sorry` is a warning) | [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md) |
| `LEAN-MODULE` | Refuses any tracked `.lean` file (`LeanIntent/`, `LeanIntentExamples/`, `LeanIntentCLI/`, `tools/`) that is not a `module` file | [Module files](#module-files) |
| `IMPORTS` | Refuses duplicate/subsumed direct imports (including redundant `Init` without `prelude`) across all tracked `.lean` files (`tools/` included), missing `.olean`/`.olean.private` files, `.olean`/header mismatches, unallowlisted unused direct imports across all built modules (`LeanIntent/`, `LeanIntentExamples/`, `LeanIntentCLI/`) via compiled `.olean` `Lean.ExtraModUses`, and stale entries in the closed `allowedUnusedImports` allowlist | [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md) |
| `AXIOMS` | Audits every built declaration's axioms (`LeanIntent/`, `LeanIntentExamples/`, `LeanIntentCLI/`), forbidding declared axioms everywhere and allowing only `propext`, `Classical.choice`, and `Quot.sound` (plus Lean's own `Lake.*` runtime axioms solely on non-theorem driver definitions in `LeanIntentCLI.Main` calling `Lake.loadPackage`) | [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md) |
| `PROCESS` | Refuses compiled pure library code (`LeanIntent/`, `LeanIntentExamples/`) that starts a process or queries where it runs or what its environment holds (except `Lean.manualRoot`); `LeanIntentCLI/` is partitioned outside `defaultTargets` and `PROCESS` | [ADR-0003](docs/adr/0003-runtime-process-audit-and-exemptions.md) |
| `CODES` | Keeps `tools/check.lean` independent of the built library by running [`tools/codes.lean`](tools/codes.lean) (which imports `LeanIntent.CodeAudit`) in a child `lean --run` process with `LEAN_PATH` pointing to the built library directory over every declaration of the pure library and its worked examples; accepts a declaration only when every attestation of a declared type's code (`Ty.Stands`), declared machine (`Machine.Stands`), declared behaviour (`Behaviour.Stands`), or declared higher-universe structure (`Structure.Stands`) among its dependencies is in the theorem form its deriving handler writes, with the exact code, isomorphism, reading, or schema/predicates the handler derives from the type's declaration, and the declaration rests on no axiom other than Lean's three, refusing it otherwise and naming the attestation or axiom | [Degenerate check](docs/degenerate-subjects.md), [Machines](docs/machines.md), [Higher-universe subjects](docs/higher-universes.md) |
| `NO-COMMENTS` | Runs the pinned `no-comments` binary (`v0.7.0`, [`tools/no-comments.pin`](tools/no-comments.pin), [`.no-comments.json`](.no-comments.json)) enforcing the ratcheted ban on Lean comments across every tracked `.lean` file against [`tools/comment-ratchet.json`](tools/comment-ratchet.json) | [ADR-0004](docs/adr/0004-ratcheted-ban-on-lean-comments.md) |
| `REGULA` | Stages and builds an isolated out-of-tree `rbeauchamp/regula` checkout pinned in [`tools/regula.pin`](tools/regula.pin) (`v0.20.0`) without adding any `[[require]]` dependency to `lakefile.toml`, runs `REGULA_PROOF=<lean-intent-dir> lake exe lint standard-logical` from the isolated build directory against the pure library `defaultTargets` (`LeanIntent`, `LeanIntentExamples`), and verifies strict proof-verdict compliance—requiring the exact passing proof verdict for this workspace, full coverage of every pure library module (with non-zero constants), and an unchanged workspace (including `RG1006` totality, `RG1012` panic-free checks, `RG2001` kernel replay, and `RG3010` unused direct imports with exact re-export hub entries in [`.regula-allow.json`](.regula-allow.json) across all claimed modules) | [`tools/regula.pin`](tools/regula.pin) |
| `LOADED` | Refuses any declaration across built modules (`LeanIntent/`, `LeanIntentExamples/`, `LeanIntentCLI/`) or under `tools/` that imports modules with environment extensions left unloaded (except `LeanIntent.Imported.stored`, which exposes only stateless header/constant/IR queries with no `Environment`) | [ADR-0009](docs/adr/0009-environment-extension-loading-and-reader-guards.md) |
| `READERS` | Refuses any pure library declaration (`LeanIntent/`, `LeanIntentExamples/`) handed an `Environment` unless it begins with `LeanIntent.asking`/`askingIn`, requires a `Loaded` proof, or appears in the named `stateless` list | [ADR-0009](docs/adr/0009-environment-extension-loading-and-reader-guards.md) |
| `--list-forbidden-tests` (alias `--tests`) | Read-only forbidden-test lister enforcing `test_policy: forbid` (not a test runner or self-check suite; proved equivalent by `Check.parseMainArgs_listForbiddenTests_iff`): lists any forbidden test constructs (`#eval`, `#guard`, `#html`, `native_decide`, `testDriver`, or project-declared test elaborators) across every tracked `.lean` file and `lakefile.toml`; must exit `0` and print nothing | [ADR-0002](docs/adr/0002-test-listing-and-pinned-lean-tokens.md) |

- **Design rationale:** [ADR-0001](docs/adr/0001-repository-checks-and-trusted-base.md), [ADR-0002](docs/adr/0002-test-listing-and-pinned-lean-tokens.md), [ADR-0003](docs/adr/0003-runtime-process-audit-and-exemptions.md), [ADR-0004](docs/adr/0004-ratcheted-ban-on-lean-comments.md), and [ADR-0009](docs/adr/0009-environment-extension-loading-and-reader-guards.md) (indexed in [`docs/adr/`](docs/adr/README.md)) state what each rule decides and what it does not.
- **CI and local validation:** both [`.github/workflows/check.yml`](.github/workflows/check.yml) (pull requests, `workflow_call` from [`.github/workflows/publish-ci-packages.yml`](.github/workflows/publish-ci-packages.yml) and [`.github/workflows/release.yml`](.github/workflows/release.yml), and `workflow_dispatch`; see [CONTRIBUTING.md](CONTRIBUTING.md#pull-requests-commits-and-triage)) and local `no-mistakes` validation (`commands.test` and `test.tests_as_evidence.list_command` in [`.no-mistakes.yaml`](.no-mistakes.yaml)) run both `tools/check.lean` commands (retaining the backward-compatible `--tests` alias of `--list-forbidden-tests` so historical base-commit comparisons stay compatible) and fail if the forbidden-test lister prints anything. A cloud session cannot run local `no-mistakes` validation; see [CONTRIBUTING.md](CONTRIBUTING.md#in-a-cloud-session-without-local-no-mistakes) for what a cloud session does alongside CI.

## Design

The obligations are Lean propositions about the record, and the store of a record's statements is Lean's environment, in which a record, once declared, has a fixed value.
