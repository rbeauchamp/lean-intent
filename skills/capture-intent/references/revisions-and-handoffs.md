# Revisions, source custody, and formal/collective handoffs

Companion reference for [`capture-intent`](../SKILL.md).

## Revisions and source custody

Keep the operative account current and identify its acceptance revision.
Retain each predecessor with its authority, reason, and affected dependents in the discoverable revision history beside the durable record, keeping history out of the acceptance input.
Never rewrite an earlier statement to make it appear to support a later reading.

**Hard ban on synthetic intender/owner attribution:** never create, edit, summarize, paraphrase, carry forward onto a changed revision, or re-date an intender-attributed quote or log entry under the intender's name (such as a `by <owner>` / `as owner` entry in a `lean-intent` `OwnersLog`) to satisfy an automated check.
When a changed revision invalidates an in-Lean owner entry, record agent-derived changes honestly under an existing covering delegation on the intender's behalf, record genuine human confirmation if actually given, or retire optional in-Lean `OwnersLog` custody to Git/ADR custody instead.

A revision never silently overwrites a change made since its author's basis, and never becomes operative before its predecessor and authority are recoverable.
The basis includes every decision-bearing definition and assumption the account imports, so unchanged text over a changed definition is a new revision.

**Handling revisions without mandatory confirmation pauses:**
Act directly from existing mission, docs, and prior direction without blocking on explicit owner confirmation gates, and attribute every revision honestly:
- **Owner-stated revisions:** an unambiguous later instruction from the intender replaces an earlier requirement (even without naming the old record); record what it supersedes and the affected dependents.
- **Agent-derived revisions and defect fixes:** refinements, clarifications, and defect or loophole fixes grounded in existing mission, docs, and prior direction proceed autonomously and are explicitly recorded as *decided on the intender's behalf* with their reason tied to intent—never presented as confirmed by the intender.
- **Editorial or factual corrections:** edits that change nothing the account requires, allows, or rules out are made directly and explicitly marked as factual corrections with their reason, without rewriting prior statements.

Pause to ask the intender **only** when a revision faces genuine intent ambiguity (such as an indirect or lower-authority contradiction with a recorded owner requirement, or a real fork unsettled by mission/docs) or crosses the **2-rule permanent floor** (un-revertible real-world/external/destructive/leak/blind-eval doors, or weakening verification, formal proof, security guarantees, or a kept owner requirement).
A consequence decided on the intender's behalf is the receiver's design, which the receiver may revise with a recorded reason while owner-stated requirements still hold.

**Evidence applicability and provenance custody:**
A decision answer or steer that changes acceptance amends the account before anything acts on it; keep the intender's own words beside it as source evidence.
Evidence applies only to the acceptance revision and result it assessed: a changed account does not inherit a prior run's authority just because the code is unchanged.
Treat a mismatch between a run's assessed revision and the current account as unresolved evidence applicability—re-validate or provide an explicit transfer argument.
A digest aids identification under stated assumptions; byte identity does not establish equivalence of meaning or evidence applicability.

Keep original communications and referents in a private provenance record for as long as any dependent relies on them (task sources with the task record, charter/project sources in a record that outlives individual tasks).
Transfer and verify custody before retiring storage; an ignored or private path alone establishes neither access control nor retention, and access is always by explicit grant.
Public artifacts carry only an authorized account—never private source text, machine-local paths, or confidential facts paraphrased from private sources; mark any reduced public account as a projection and never let it replace verifier acceptance input.
After a reset, read the current account, open items, and recorded decisions before acting; change an earlier recommendation only with a recorded reason (new evidence, changed authority, or corrected reasoning).

## Formal and collective handoffs

Keep intent in the form given (words, demonstration, formal object, interaction) beside any restatement.
Where intent is already formal, preserve its semantic domain, definitions, environment assumptions, required inputs, progress, authority, resource envelope, and trusted boundaries, and connect its proofs to the delivered implementation.
Where two authoritative representations of one intent both have formal semantics, their equivalence is a proof obligation; for a delegated implementation, prove both refinement and realizability, since subset inclusion alone admits an impossible or idle child contract.

For multiple receivers, give each the shared purpose, its own obligation and resource share, and the environment and coordination assumptions under which their contracts compose to the mission; replication never multiplies authority or resource grants, and disjoint files alone do not establish safe composition.
For multiple intenders, apply their authorized combination and conflict procedure: intersecting proposals, counting copies of one principal, or picking the most ambitious statement creates no authority; isolate conflicting cores, continue compatible authorized work, and surface genuine conflicts to whoever may decide them.

For blind independent discovery rounds, give every peer the same primary facts and prompt without your conclusions, seal your own draft before seeing theirs, and disclose any earlier exposure; cross-review rounds exchange conclusions explicitly under their owning protocol.
For Lean intent records, [intent-first](../../intent-first/SKILL.md)'s Step 3 owns blind formalization sealing and comparison.
