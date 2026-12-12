---
name: intent-first
description: >-
  Carry a deliverable of a Lean project from the owner's words to proved code with the specification settled first: an intent record written with the lean-intent library from the account capture-intent produces, proved adequate, compared with an independent blind formalization in a fresh isolated session, and checked against a plain restatement of the owner's intent that the owner confirms, all before any implementation is written and proved against it.
  Load when a task, or the instructions of the Lean project you work in, ask for a deliverable to be built, changed or proved intent-first, or name this skill, an intent record or lean-intent's obligations, and when invoked by name.
user-invocable: true
---

# intent-first

Intent-first is a form of intent-driven development in which the owner's intent is written in Lean and the code is proved against it rather than tested.
The method was called spec-first until 2026-11-03, when the owner renamed it intent-first, so records written before then may call it by that name.

A proof shows that code meets its specification, never that the specification says what the owner meant, and a specification that misses the owner's intent is a bug of the same standing as code that misses its specification: this is the premise [lean-intent's README](../../README.md) opens with, and the one this skill serves.
This skill orders the work on one deliverable so that every link below the owner's intent is proved, and the one link no proof reaches, from the owner's words to their first formal statement, stays small, is read a second time blind, and is checked against a restatement of the owner's intent that the owner confirms, before any code exists.

The owner's attention in this method goes to their intent, never to the record's details, by the division between the owner and the agents that [capture-intent](../capture-intent/SKILL.md) states in its section on questions, consequences and unequal minds; this skill applies that division to intent records (step 4).
So a record of the owner's intent describes a system's contract, and a record for an internal function is the agents' design, which the owner does not test or verify, derived from that contract and never presented as the owner's intent.
Below the owner's intent, each property, hypothesis and consequence of a record is the agents' work under that division: derived from the owner's intent and checked against it.

Each part has an owner, and this skill restates none of them:

- [capture-intent](../capture-intent/SKILL.md), published beside this skill, owns how the owner's words become an account of what is wanted, and the division between the owner and the agents; load it by name, or read that file where your tool does not load skills.
- The lean-intent library (https://github.com/rbeauchamp/lean-intent), in whose repository this skill ships, owns the intent record and the proved checks named below; its documentation ([`README.md`](../../README.md), [`SPEC.md`](../../SPEC.md), the document of each feature under `docs/`, and the decision records under `docs/adr/`) is authoritative wherever this skill summarizes it.
- The project you work in owns how its builds and proofs run, where its files go, how it audits axioms, and what counts as evidence.
- No checker requires a project to state these results: Regula's issue to enforce them in each project's checks (rbeauchamp/regula#485) was closed as not planned on 2026-10-31, and a project states lean-intent's obligations as theorems of its own.
  The project's build checks each theorem it states, lean-intent's optional confirmation check (step 4) checks what it decides when adopted, and its required-theorems check (step 4, and Throughout, item 7) refuses, once it reads a value of `LeanIntent.Required`, a deliverable with no `Required` value or with several, any value whose typed `O2`, `O2Run`, `O3`, `O4`, `O5`, blind comparison, or `additional` theorems lie outside Lake's build list, a deferred `O2Run` on an implemented deliverable, or a self-comparison; that any extra shape-dependent theorems beyond those typed fields are listed in `additional`, nothing but your own report shows.

## Terms

- **Deliverable**: one thing the project promises, such as a function, a step of a system with state, a data format or a value.
- **Subject**: what an intent record is about, a value of a Lean type `W`; an implementation is read as a subject in step 5.
- **Intent record**: a `LeanIntent.IntentRecord W` with four fields: `shape`, what kind of subject it is; `dom`, the named domain hypotheses; `props`, the named properties, each a `LeanIntent.Clause W` (a name and a `W → Prop`); and `vocab`, the predicates the properties are written in.
  `r.Meets w` says every hypothesis and every property of `r` holds of `w`; `r.Fulfilled w` says the properties hold of `w` wherever the hypotheses do.
- **Consequence**: a statement about the record, given in plain words beside the theorem that proves it, of one of three forms: the record requires `P` (`∀ w, r.Meets w → P w`), rules out `x` (`¬ r.Meets x`), or still allows `y` (`r.Meets y`); and the freedom O5 leaves between the subjects that meet it (step 2).
  Steps 2 and 4 add three kinds outside those forms: a trivial witness that meets a pair, beside the theorem that it does; a pair, or the neighbour of a theorem kept for an attack (step 2), left unproved, labelled so; and what an external tool did, beside its measurement instead of a theorem.
  Step 4 gives each consequence a status against the owner's intent: it follows from that intent, it was decided on the owner's behalf, or it is a fork the owner decides.
- **Fork**: a fork in the owner's intent, as [capture-intent](../capture-intent/SKILL.md) defines one in its section on questions, consequences and unequal minds.
  A point that changes only a detail the agents chose, and nothing the owner gets at the level of their intent, is not a fork: by capture-intent's division the owner's intent for such a detail sits one level up, in the purpose it serves, and the agents settle the point against that purpose.
- **Precondition-postcondition pair**: what a property says for each input: the input is whatever the implementation does not choose (an argument, a state, a world from a class), the precondition is what the record demands of that input (a domain hypothesis or a guard inside the property, `True` where it demands nothing), and the postcondition is what the property then asks.
  Every property gives at least one pair; a property of a value with no input gives one whose only input is trivial.
  lean-intent states a pair as a `LeanIntent.Pair`, with its `Input`, `pre` and `post` (`LeanIntent/Pairs.lean`, [docs/pairs.md](../../docs/pairs.md)); `r.PairOf c q` says that `q` is a pair of the property `c` of the record `r`, met by exactly the subjects of which `c` holds wherever the domain hypotheses do; and `Pair.whole r c` is the pair every property has, whose only input is trivial (`pairOf_whole`).
- **Subject that can refuse**: one that the record's source or its type gives an outcome declining or failing the work: an error, a refusal, an incomplete result, a check's rejecting verdict.
  Read this from those two, never from what an implementation does.
  An absent answer that is itself the correct answer, such as a lookup of a missing key, is not one, and a subject with no such outcome takes neither of step 2's two checks for this kind of subject.
- **Act and preparation**: for a subject whose type can perform operations, an act is an operation that sets state a later response can depend on, such as a write, a removal or setting a search path; read this from the cases of its effect type, never from what an implementation calls.
  An operation's preparation is the earlier act its response depends on, such as the copy that a load of the copied file needs.

## Before you start

This skill ships in lean-intent's repository, beside the library it describes, so that the method and the library change together; its text was checked against lean-intent's `main` at commit `96703e9` (2026-11-03), its use of the trivial-witness check (rbeauchamp/lean-intent#41) and of the implementation check (#38) against `main` at commit `f27effd` (2026-11-05), which holds the trivial-witness check's scripts of timed actions (#46) and the declaration of a deliverable awaiting its implementation (#52), its use of the execution check against the change that added that check (#51), its use of the required-theorems check against the change that added that check (#62), its use of both checks' coverage of machines against the change that added it (#43), and its use of further higher-universe coverage (`CoveredBehaviour`, `CoveredStructure`) against the change that added it (#76).
At `96703e9` the library holds the record, the obligations O1 to O5 with the theorems that prove their formers correct, the progress theorem, the refinement link and the precondition-postcondition pair obligation, and each check the method calls except the trivial-witness check, the implementation check, the execution check and the required-theorems check, with its document under `docs/`, reached from the README: cone exclusion, which refuses a record that depends on its own implementation (`docs/cone-exclusion.md`, rbeauchamp/lean-intent#2); the owner's answers kept across revisions (`docs/answers.md`, #3); the rendering of a record for its owner, with its audited printer (`docs/rendering.md`, #4); the confirmation check, with the owners' log it reads (`docs/confirmation.md` and `docs/owners-log.md`, #5); and the degenerate-subject check (`docs/degenerate-subjects.md`, #6).
The trivial-witness check of a pair, with its document (`docs/trivial-witnesses.md`, #41), was added after `96703e9`, and so were its scripts of timed actions whose clock sits inside an argument or is the subject's only argument (#46), the implementation check, with its document (`docs/implementation.md`, #38), its declaration of a deliverable awaiting its implementation (#52), the execution check, which checks that each executable a project says runs a deliverable reaches its recorded implementation from `main`, with its document (`docs/execution.md`, #51), the degenerate-subject check's codes of the recursive, nested and mutual types a project declares (#23), the required-theorems check, with its document (`docs/required-theorems.md`, #62), both checks' coverage of subject types whose values carry their own memory type, machines such as an agent with its own memory (`docs/machines.md`, #43), and further higher-universe behavioural and structural coverage (`docs/higher-universes.md`, #76).
One interim stand-in remains, for the degenerate subjects of a type the degenerate-subject check covers neither by a code (`Covered`) nor by higher-universe coverage (`CoveredMachine`, `CoveredBehaviour`, `CoveredStructure`) ([references/interim-checks.md](references/interim-checks.md)); use it for such a type, and name it in your report as a link that nothing checks yet.

Add lean-intent to the project's Lake configuration as a dependency pinned to a commit of its `main`, following the project's own rules for dependencies: its README shows the `lakefile.toml` form, and in a `lakefile.lean` it is `require "lean-intent" from git "https://github.com/rbeauchamp/lean-intent" @ "<commit>"`.
lean-intent builds on the Lean release its `lean-toolchain` names; a project on another release cannot take it as it is, so report that instead of changing either toolchain.
For a read-only audit of an external Lean 4 repository without modifying upstream files or adding `lean-intent` as a dependency (including when its `lean-toolchain` differs), follow [Auditing external Lean specifications](../../docs/auditing-external-specs.md) instead of changing either toolchain.
Every Lean file of lean-intent is a `module` file, so a project's `module` file can import it; where a file you write is one, lean-intent's specification ([`SPEC.md#module-files`](../../SPEC.md#module-files)) says what it imports with `import all` or with `meta`, and why a proof by reduction over a declared type's code needs `import all Init.Prelude`.

## Turnkey CLI commands

`lean-intent` ships a thin runnable CLI (`lake exe lean-intent/lean-intent` from a dependent Lake workspace, or `scripts/lean-intent.sh` from an installed plugin checkout) kept outside the pure `LeanIntent` library:

- `lean-intent init [--isolated] [--with-owners-log]` scaffolds a ready-to-build starter specification module or isolated `specification/` sub-package (default omits `OwnersLog` boilerplate and includes `Required` so `init` → `lake build --wfail` → `check` passes cleanly for Git + ADR workflows; pass `--with-owners-log` to opt into an in-Lean `OwnersLog`).
- `lean-intent render <Decl> [--exact | --checked]` prints `#render_intent` / `#render_intent_exact` / `Confirmation.Read.renderChecked` directly in the project's Lake environment.
- `lean-intent answer --deliverable <Decl> --target <restatement|consequence:NAME> ...` emits the exact canonical `lean-intent statement 1` block for projects using an `OwnersLog`.
- `lean-intent check [--dir <path>] [--parent <path>] [--exclude-module <Mod>...] [--strict] [--no-awaiting] [--require-confirmation] [--exempt <Exe>...]` runs `Cone`, `CodeAudit`, opt-in `Confirmation` (auto-run when an `OwnersLog` is declared in built modules or `--require-confirmation` is passed; skipped otherwise), `Implementation`, `Required`, bounded-memory isolated `Execution`, and standard-axiom auditing in one command.

## Step 1. From the owner's words to an intent record

Apply [capture-intent](../capture-intent/SKILL.md) to the owner's words, start at the level where the owner holds an intent, record provenance for adopted statements, write the `IntentRecord` in its own module before reading any implementation, and choose the matching `Shape`.
Read the full normative procedure before executing Step 1: [references/step-1-and-2-adequacy.md#step-1-from-the-owners-words-to-an-intent-record](references/step-1-and-2-adequacy.md#step-1-from-the-owners-words-to-an-intent-record).

## Step 2. Prove the record adequate

Prove `O2`, `O2Run` (mandatory pre-confirmation for any subject that can refuse), `O3`, `O4`, `O5`, cone independence (`Cone.requireIndependent`), degenerate/higher-universe verdicts (`Verdicts` / `MachineVerdicts` / `BehaviourVerdicts` / `StructureVerdicts`, or [references/interim-checks.md](references/interim-checks.md)) with `CodeAudit.requireCodes`, shared-value checks, pair obligations (`OPair`), trivial-witness verdicts (`WitnessVerdicts` / `MachineWitnessVerdicts` / `BehaviourWitnessVerdicts` / `StructureWitnessVerdicts`), refusal/healthy-input/acts/preservation/role/external-hypothesis/stream-contract attacks as applicable.
Read the full normative procedure before executing Step 2: [references/step-1-and-2-adequacy.md#step-2-prove-the-record-adequate](references/step-1-and-2-adequacy.md#step-2-prove-the-record-adequate).

## Step 3. An independent blind formalization

Seal your record locally first, run an independent blind reading in a fresh isolated session with all three paths to the protected set closed ([references/blind-formalization.md](references/blind-formalization.md)), commit both the blind formalization and comparison theorems where the proof check builds them, and compare them formally (`BlindComparison.records` or `.cases`).
Read the full normative procedure before executing Step 3: [references/step-3-and-4-confirmation.md#step-3-an-independent-blind-formalization](references/step-3-and-4-confirmation.md#step-3-an-independent-blind-formalization).

## Step 4. The owner confirms their intent, and the agents check the record against it

Measure any external-tool consequences, write plain words last from the finished predicates, have the owner confirm the plain restatement and decide real forks, and record `Deliverable`, `AwaitingImplementation`, and `Required` verified by `Implementation.Read.check` and `Required.Read.check` (or `lean-intent check`).
Distinguish **mission-level / system-contract intent changes** (any edit that alters what the deliverable requires, explicitly allows, or rules out at the owner's level, which requires explicit human owner confirmation before implementation) from **strictly-tightening defect or loophole fixes below confirmed intent** (such as closing parser or control-character edge cases while leaving every owner-confirmed contract, healthy-input commitment, and kept owner answer intact and strictly stronger, with no fork, one-way door, or quality-for-cost trade-off — permitted autonomously under independent formal review, explicitly marked *decided on the owner's behalf*, without pausing synchronously for rubber-stamp confirmation).
`OwnersLog` / `Confirmation.Read.check` is an optional in-Lean provenance layer: projects using Git + ADRs record confirmation and below-owner tightening decisions in their committed confirmation/decision documents (keeping `Explanation.restatement := .unconfirmed`), while projects opting into machine-checked in-Lean provenance also declare `OwnersLog` and pass `--require-confirmation` to `lean-intent check`.
**Hard ban on synthetic owner attribution:** never create, edit, summarize, paraphrase, carry forward onto a changed `revisionText`, or re-date an owner-attributed `OwnersLog` quote (`by <owner>` / `as owner`) or `Restatement.confirmed <owner>` / `Settled.answered (.owner <owner>)` claim to satisfy `Confirmation.Read.check`; when a repository opts into `OwnersLog` and a change alters `LeanIntent.Render.revisionText`, either obtain genuine human owner re-confirmation, record below-owner changes honestly under an existing covering delegation (`Restatement.unconfirmed` and `Settled.answered (.onBehalf ...)`), or retire `OwnersLog` back to the `v0.7.0` opt-in default (Git + ADR custody) rather than fabricating owner words.
Write no implementation for a new deliverable or a mission-level intent revision until Step 4 is confirmed.
Read the full normative procedure before executing Step 4: [references/step-3-and-4-confirmation.md#step-4-the-owner-confirms-their-intent-and-the-agents-check-the-record-against-it](references/step-3-and-4-confirmation.md#step-4-the-owner-confirms-their-intent-and-the-agents-check-the-record-against-it).

## Step 5. Write the code and prove it against the specification

Prove `Refines` / `Refines.meets` against the executing constant, re-run cone exclusion and shared-value/effect checks, retire `AwaitingImplementation`, declare `Implementation` or `ImplementationVia` and `Runs`, update `Required`, and verify `Implementation`, `Required`, `Execution` (`check` / `checkStrict`), and (when using an `OwnersLog`) `Confirmation`.
Read the full normative procedure before executing Step 5: [references/step-5-and-throughout.md#step-5-write-the-code-and-prove-it-against-the-specification](references/step-5-and-throughout.md#step-5-write-the-code-and-prove-it-against-the-specification).

## Throughout & Report

Apply claim-to-theorem discipline, single proved parsers, closed formats, honest claim labelling, theorem-backed check citations, external-boundary dispositions, committed built-module enforcement, and the complete deliverable report checklist: [references/step-5-and-throughout.md#throughout](references/step-5-and-throughout.md#throughout) and [references/step-5-and-throughout.md#report](references/step-5-and-throughout.md#report).
