---
name: intent-first
description: >-
  Carry a deliverable of a Lean project from the owner's words to proved code with the specification settled first: write a Lean intent record from capture-intent's account, prove adequacy obligations, compare with an independent blind formalization in a fresh isolated session, and check against a plain-English restatement grounded in existing intent, docs, and prior direction (asking the owner only on genuine intent ambiguity, irreversible boundaries, or weakened guarantees or kept owner requirements) before proving the implementation against it.
  Load when a task, or the instructions of the Lean project you work in, ask for a deliverable to be built, changed or proved intent-first, or name this skill, an intent record or lean-intent's obligations, and when invoked by name.
user-invocable: true
---

# intent-first

Intent-first is intent-driven development in Lean 4: specify what is wanted as a formal `IntentRecord`, prove the specification adequate before writing code, and prove the implementation against it rather than testing it.

A proof shows that code meets its specification, never that the specification says what the owner meant.
This skill keeps the one gap no proof reaches—from plain-language intent to formal specification—small, independently audited by a blind second reading, and checked against a plain-English restatement grounded in existing intent (`INTENT.md`, or `MISSION.md` for open-ended grand-challenge scientific research programs), docs, and prior direction before writing and proving code against it.

By [capture-intent](../capture-intent/SKILL.md)'s authority division, a record of owner intent describes a system contract while an internal function's record is agent design derived from that contract.
Act directly from existing intent, docs, and prior direction without pausing for mandatory owner confirmation; maintain strict honest attribution and escalate to the owner only on genuine intent ambiguity or the 2-rule permanent floor (Step 4).

Each part has one owner:

- [capture-intent](../capture-intent/SKILL.md) owns turning intent into a standalone operative account, honest attribution, and when to ask the owner.
- The `lean-intent` library ([`INTENT.md`](../../INTENT.md), [`README.md`](../../README.md), [`SPEC.md`](../../SPEC.md), `docs/`, `docs/adr/`) is authoritative for project intent, record definitions, obligations, and post-build checks.
- The host Lean project owns its build layout, axiom audits, and evidence rules.
- Projects state `lean-intent`'s obligations as theorems of their own checked by the project's build; `LeanIntent.Required.Read.check` verifies `Required` coverage (`O2`, `O2Run`, `O3`, `O4`, `O5`, blind comparison, and `additional` theorems) against Lake's built modules, and optional `LeanIntent.Confirmation.Read.check` audits an opt-in `OwnersLog` when adopted.

## Terms

- **Deliverable**: one unit the project promises (a function, stateful step, data format, or value).
- **Subject**: what an intent record describes, a value of a Lean type `W`; an implementation maps to a subject in Step 5.
- **Intent record**: a `LeanIntent.IntentRecord W` with `shape`, named domain hypotheses `dom`, named properties `props` (`LeanIntent.Clause W`), and `vocab`. `r.Meets w` says `dom` and `props` hold of `w`; `r.Fulfilled w` says `props` hold wherever `dom` holds.
- **Consequence**: a plain-English statement paired with its theorem (`∀ w, r.Meets w → P w`, `¬ r.Meets x`, `r.Meets y`, or `O5` freedom), plus trivial witnesses, unproved pairs/neighbours labelled unproved, and external-tool measurements. Step 4 assigns each consequence an honest attribution status against existing intent.
- **Fork**: genuine ambiguity in owner intent, as [capture-intent](../capture-intent/SKILL.md) defines it—unsettled by existing intent, docs, and prior direction and materially changing what the owner gets. Internal design choices below the system contract are not forks; agents settle them against the project's intent and record them as decided on the owner's behalf.
- **Precondition-postcondition pair**: what a property demands for each externally chosen input (`LeanIntent.Pair`, `LeanIntent/Pairs.lean`, [docs/pairs.md](../../docs/pairs.md)), proved via `r.PairOf c q` or `Pair.whole r c` (`pairOf_whole`).
- **Subject that can refuse**: one whose source or type admits declining/failing outcomes (errors, refusals, rejecting verdicts)—read from source and type, never from an implementation. An absent value that is itself a valid answer (such as a missing map key) is not a refusal.
- **Act and preparation**: for an effectful subject, an act sets state that later responses can depend on (read from the effect type's cases, never from an implementation); a preparation is an earlier act a later response requires.

## Before you start

This skill ships beside the `lean-intent` library, which provides: intent records and obligations `O1`–`O5`, progress, refinement, and pairs ([docs/intent-record.md](../../docs/intent-record.md), [docs/obligations.md](../../docs/obligations.md), [docs/refinement.md](../../docs/refinement.md), [docs/pairs.md](../../docs/pairs.md)); cone exclusion ([docs/cone-exclusion.md](../../docs/cone-exclusion.md)); kept answers ([docs/answers.md](../../docs/answers.md)); audited rendering ([docs/rendering.md](../../docs/rendering.md)); optional in-Lean `OwnersLog` and confirmation checking ([docs/owners-log.md](../../docs/owners-log.md), [docs/confirmation.md](../../docs/confirmation.md)); degenerate-subject and trivial-witness checks including declared recursive/nested/mutual types, timed-action scripts, `Type 1` machines, and higher-universe behaviours/structures ([docs/degenerate-subjects.md](../../docs/degenerate-subjects.md), [docs/trivial-witnesses.md](../../docs/trivial-witnesses.md), [docs/machines.md](../../docs/machines.md), [docs/higher-universes.md](../../docs/higher-universes.md)); and post-build `Implementation` / `AwaitingImplementation`, `Execution`, and `Required` checks ([docs/implementation.md](../../docs/implementation.md), [docs/execution.md](../../docs/execution.md), [docs/required-theorems.md](../../docs/required-theorems.md)).
For any type covered by none of `Covered`, `CoveredMachine`, `CoveredBehaviour`, or `CoveredStructure`, apply the interim degenerate-subject stand-in ([references/interim-checks.md](references/interim-checks.md)) and report it as unchecked by the library.

Pin `lean-intent` in the project's Lake configuration to a release tag or commit of `main` matching the project's `lean-toolchain` (see [`README.md`](../../README.md)); if toolchains differ, report that instead of changing either toolchain.
For read-only audits of external Lean 4 repositories without modifying upstream files or matching toolchains, follow [Auditing external Lean specifications](../../docs/auditing-external-specs.md).
Every library file is a Lean `module` file; see [`SPEC.md#module-files`](../../SPEC.md#module-files) for `import all`, `meta import`, and `public import` rules.

## Turnkey CLI commands

`lean-intent` ships a thin runnable CLI (`lake exe lean-intent/lean-intent` from a dependent Lake workspace, or `scripts/lean-intent.sh` from a plugin checkout) kept outside the pure `LeanIntent` library:

- `lean-intent init [--isolated] [--with-owners-log]` scaffolds a starter specification module or isolated `specification/` sub-package (default omits `OwnersLog` boilerplate and includes `Required` so `init` → `lake build --wfail` → `check` passes out of the box for Git + ADR workflows; pass `--with-owners-log` only when opting into an in-Lean `OwnersLog`).
- `lean-intent render <Decl> [--exact | --checked]` prints `#render_intent` / `#render_intent_exact` / `Confirmation.Read.renderChecked` in the project's Lake environment.
- `lean-intent answer --deliverable <Decl> --target <restatement|consequence:NAME> ...` emits the canonical `lean-intent statement 1` block for projects opting into an `OwnersLog`.
- `lean-intent check [--dir <path>] [--parent <path>] [--exclude-module <Mod>...] [--strict] [--no-awaiting] [--require-confirmation] [--exempt <Exe>...]` runs `Cone`, `CodeAudit`, opt-in `Confirmation` (auto-run only when an `OwnersLog` exists in built modules or `--require-confirmation` is passed; skipped otherwise), `Implementation`, `Required`, bounded-memory isolated `Execution`, and standard-axiom auditing in one command.

## Step 1. From the owner's words to an intent record

Apply [capture-intent](../capture-intent/SKILL.md) to the owner's words and existing project intent (`INTENT.md`—or `MISSION.md` for open-ended grand-challenge scientific research programs, never both at the root; `VISION.md` is retired) and docs, start at the level where the owner holds intent, record provenance for adopted statements, write the `IntentRecord` in its own module before reading any implementation, and choose the matching `Shape`.
Read the full normative procedure before executing Step 1: [references/step-1-and-2-adequacy.md#step-1-from-the-owners-words-to-an-intent-record](references/step-1-and-2-adequacy.md#step-1-from-the-owners-words-to-an-intent-record).

## Step 2. Prove the record adequate

Prove `O2`, `O2Run` (required before implementation for any subject that can refuse), `O3`, `O4`, `O5`, cone independence (`Cone.requireIndependent`), degenerate/higher-universe verdicts (`Verdicts` / `MachineVerdicts` / `BehaviourVerdicts` / `StructureVerdicts`, or [references/interim-checks.md](references/interim-checks.md)) with `CodeAudit.requireCodes`, shared-value checks, pair obligations (`OPair`), trivial-witness verdicts (`WitnessVerdicts` / `MachineWitnessVerdicts` / `BehaviourWitnessVerdicts` / `StructureWitnessVerdicts`), and refusal/healthy-input/acts/preservation/role/external-hypothesis/stream-contract attacks as applicable.
Read the full normative procedure before executing Step 2: [references/step-1-and-2-adequacy.md#step-2-prove-the-record-adequate](references/step-1-and-2-adequacy.md#step-2-prove-the-record-adequate).

## Step 3. An independent blind formalization

Seal your record locally first, run an independent blind reading in a fresh isolated session with all three paths to the protected set closed ([references/blind-formalization.md](references/blind-formalization.md)), commit both the blind formalization and comparison theorems where the proof check builds them, and compare them formally (`BlindComparison.records` or `.cases`).
Read the full normative procedure before executing Step 3: [references/step-3-and-4-confirmation.md#step-3-an-independent-blind-formalization](references/step-3-and-4-confirmation.md#step-3-an-independent-blind-formalization).

## Step 4. Check the record against plain-English intent and record attribution

Measure any external-tool consequences, write plain words last from the finished predicates, check every consequence against the plain-English restatement grounded in existing intent, docs, and prior direction, and record `Deliverable`, `AwaitingImplementation` (until Step 5 proves the implementation), and `Required` verified by `Implementation.Read.check` and `Required.Read.check` (or `lean-intent check`).

**No mandatory confirmation pause:** Do not block building, proving, or merging waiting for explicit owner confirmation of a plain-English restatement, and never require a browser-comment URL or confirmation ceremony before implementing.
Act directly from existing intent, docs, and prior direction, and ask the owner **only** when:
1. Their intent is **genuinely ambiguous** (a real fork unsettled by existing intent, docs, or prior direction that materially changes what the owner receives); or
2. An action crosses the **2-rule permanent floor**: un-revertible real-world/external/destructive/leak/blind-eval doors, or weakening verification, formal proof, security guarantees, or a kept owner requirement.

**Honest attribution and opt-in `OwnersLog`:** Clearly distinguish owner-stated requirements from agent-derived specs and decisions (keeping `Explanation.restatement := .unconfirmed` under the default Git + ADR workflow, where `lean-intent check` skips `Confirmation.Read.check` cleanly).
**Hard ban on synthetic owner attribution:** never create, edit, summarize, paraphrase, carry forward onto a changed `revisionText`, or re-date an owner-attributed quote or `OwnersLog` entry (`by <owner>` / `as owner`) or `Restatement.confirmed <owner>` / `Settled.answered (.owner <owner>)` claim to satisfy a check.
When a repository opts into `OwnersLog` (`--require-confirmation`) and a change alters `LeanIntent.Render.revisionText`, either record agent-derived changes honestly under an existing covering delegation (`Restatement.unconfirmed` and `Settled.answered (.onBehalf ...)`), record genuine human confirmation if actually given, or retire `OwnersLog` back to the Git + ADR default.

Read the full normative procedure before executing Step 4: [references/step-3-and-4-confirmation.md#step-4-check-the-record-against-plain-english-intent-and-record-attribution](references/step-3-and-4-confirmation.md#step-4-check-the-record-against-plain-english-intent-and-record-attribution).

## Step 5. Write the code and prove it against the specification

Prove `Refines` / `Refines.meets` against the executing constant, re-run cone exclusion and shared-value/effect checks, retire `AwaitingImplementation`, declare `Implementation` or `ImplementationVia` and `Runs`, update `Required`, and verify `Implementation`, `Required`, `Execution` (`check` / `checkStrict`), and (when using an `OwnersLog`) `Confirmation`.
Read the full normative procedure before executing Step 5: [references/step-5-and-throughout.md#step-5-write-the-code-and-prove-it-against-the-specification](references/step-5-and-throughout.md#step-5-write-the-code-and-prove-it-against-the-specification).

## Throughout & Report

Apply claim-to-theorem discipline, single proved parsers, closed formats, honest claim labelling, theorem-backed check citations, external-boundary dispositions, committed built-module enforcement, and the complete deliverable report checklist: [references/step-5-and-throughout.md#throughout](references/step-5-and-throughout.md#throughout) and [references/step-5-and-throughout.md#report](references/step-5-and-throughout.md#report).
