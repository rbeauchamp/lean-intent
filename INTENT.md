# Lean Intent — Project Intent

Owner intent, standing invariants, and design principles for `rbeauchamp/lean-intent`. See [`README.md`](README.md) for quick installation and starter usage, [`SPEC.md`](SPEC.md) for the technical specification, and [`CONTRIBUTING.md`](CONTRIBUTING.md) for contributor and verification rules.

## Purpose

Formal verification proves that code meets its specification, never that the specification says what its owner meant. Lean Intent helps Lean projects—and the coding assistants working in them—settle what is actually wanted before any code is written, with zero external dependencies and zero tests.

The obligations are Lean propositions about the record, and the store of a record's statements is Lean's environment, in which a record, once declared, has a fixed value.

## Standing Invariants

- **Kernel-checked claims:** Every claim the library makes about itself is a theorem Lean's kernel checks, resting only on Lean's own axioms, except the assumptions listed in [`SPEC.md#what-is-trusted`](SPEC.md#what-is-trusted) and in each feature's document.
- **Zero tests:** The repository has no tests.
- **Authority split:** Agents act directly from existing intent (`INTENT.md`, or `MISSION.md` for open-ended grand-challenge scientific research programs), docs, and prior direction without blocking building, proving, or merging on mandatory owner confirmation of a plain-English restatement, keep attribution strictly honest (separating owner-stated requirements from agent-derived specs and decisions recorded as *decided on the owner's behalf*), and ask the owner **only** when intent is genuinely ambiguous (a real fork unsettled by intent, docs, or prior direction) or when an action crosses the 2-rule permanent floor (un-revertible real-world/external/destructive/leak/blind-eval doors, or weakening verification, formal proof, security guarantees, or a kept owner requirement). [`capture-intent`](skills/capture-intent/SKILL.md) states that division in its section on questions, consequences, and unequal minds, and [`intent-first`](skills/intent-first/SKILL.md) applies it to intent records.

## Radical Simplicity

An API, specification, proof, or implementation is not complete merely because it works; it is complete only when nothing left can be removed without losing required capability, clarity, or guarantees.

- **Single authoritative mechanism:** Every behavioral decision, policy boundary, contract, and persistence record has one authoritative owner and code path—no parallel control planes, overlapping mode flags, duplicate concepts, or redundant extension layers.
- **Deterministic boundaries over prose guesswork:** Whenever the system already observes the state needed to pause, refuse, or advance, enforce that boundary in types, proofs, or code rather than shipping ambiguous knobs backed by written warnings.
- **Subtraction over layering:** When a simpler mechanism replaces an older one, delete the superseded code, flag, workaround, or fallback path in the same change. Any unavoidable external compatibility or migration bridge (honoring SemVer on public interfaces) must state an explicit retirement date and measurable exit trigger.
- **Minimal justified surface area:** Every public interface, command, flag, configuration key, abstraction, and document must earn its ongoing cognitive, verification, and failure-mode cost against the simplest sound alternative.
- **Non-weakening boundaries:** Radical simplicity is never literal code-golfing and never removes guarantees. Independent checks separated by a trust boundary (such as author vs. independent checker, local gate vs. clean-room CI, or formal proof vs. independent blind reading), fail-closed security/custody guards, formal proofs, and structures required by measured operational constraints are essential, not duplication. Prefer unentangled clarity over clever compression, and avoid gratuitous churn on already-clean working code.
