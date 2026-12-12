# Revisions, source custody, and formal/collective handoffs

Companion reference for [`capture-intent`](../SKILL.md).

## Revisions and source custody

Keep the operative account current and identify its acceptance revision.
Retain each predecessor with its authority, reason and affected dependents in the discoverable revision history kept with the account's durable record, and keep that history out of the acceptance input.
Never rewrite an earlier statement to make it appear to support a later reading.
**Hard ban on synthetic intender/owner attribution:** never create, edit, summarize, paraphrase, carry forward onto a changed revision, or re-date an intender-attributed quote or log entry under the intender's name (such as a `by <owner>` / `as owner` entry in a `lean-intent` `OwnersLog`) to satisfy an automated check; when a changed revision invalidates an in-Lean owner entry, obtain genuine human confirmation, record below-owner work honestly under an existing covering delegation on the intender's behalf, or retire in-Lean log custody to Git/ADR custody instead.
A revision never silently overwrites a change made since its author's basis, and never becomes operative before its predecessor and authority are recoverable.
The basis includes the decision-bearing definitions and assumptions the account imports, so an unchanged text over a changed definition is a new revision.
Distinguish three classes of post-confirmation change: **mission-level / system-contract intent changes** (which alter what the confirmed account requires, explicitly allows, or rules out at the intender's level, and require explicit human confirmation before dependent work), **strictly-tightening defect or loophole fixes below confirmed intent** (which close edge cases or loopholes while keeping every confirmed requirement, permitted behavior, and healthy-input commitment intact and strictly stronger, without introducing a fork, one-way door, or quality-for-cost trade-off — permitted autonomously under independent formal review and explicitly recorded as *decided on the intender's behalf*, never as intender-confirmed), and **editorial/factual corrections** (which change nothing about acceptance).
A consequence the intender confirmed is a requirement of the revision it confirms, which every later refinement must go on meeting.
An authorized later instruction replaces it when the intended replacement is unambiguous, even if the instruction does not name the consequence or its record ("for this task, replace CSV output with JSON"): the receiver records what it supersedes and the affected dependents.
A contradiction that arrives only indirectly, or from an authority below the one that confirmed it, or that leaves authority, meaning or scope unresolved, is surfaced, never treated as a replacement ("make synchronization seamless" does not lift a confirmed offline requirement).
A consequence decided on the intender's behalf is the receiver's design, not a requirement of the account: the receiver may revise it with a recorded reason while the confirmed restatement still holds.
A decision answer or steer that changes acceptance amends the account before anything acts on it; the owner's own words stay as source evidence beside it, and a validation run already under way is reconciled with the change as below.
Evidence applies only to the acceptance revision and result it assessed, and every dependent effect, landing included, needs evidence applicable to the operative revision at the moment it is authorized.
A changed account does not inherit a previous run's authority because the branch or the code is unchanged.
A digest supports identification under its stated assumptions; byte identity, even established directly, does not establish equivalence of meaning or evidence applicability.
Treat a mismatch between a run's assessed revision and the current account as evidence whose applicability is unresolved, and re-validate or give an explicit transfer argument.
Keep original communications and what they refer to in a private provenance record you keep; task sources follow the task's durable record, and project or charter sources live in a record that outlives any one task.
Keep them while the account or anything depending on it relies on them.
Before the owner of that storage retires (a task's cleanup, a retired agent's storage), transfer and verify custody of every source or revision a surviving dependent still needs; a private or ignored location alone establishes neither access control nor retention.
Access is by grant, and being a model, a reviewer or a subprocess confers none.
Public artifacts carry an authorized account, never private source text, private paths, or confidential facts, identities or incidents paraphrased from private sources; mark a reduced public account as a projection, and never let it replace the acceptance a verifier uses.
After a reset, read the current account, its open items and recorded decisions before acting.
Change an earlier recommendation only with a recorded reason: new evidence, changed authority or corrected reasoning.

## Formal and collective handoffs

Intent may arrive as words, a demonstration, a formal object, an interaction or a concept the intender has just made; keep it in the form it was given, beside any restatement.
Where intent is already formal, keep its semantic domain, definitions, environment assumptions, required inputs, progress, authority, resource envelope and trusted boundaries, and connect its proofs to the delivered implementation.
Where two authoritative representations of one intent both have formal semantics, their equivalence is itself a proof obligation.
For a restatement, establish equivalence where the formalism allows; for a delegated implementation, establish refinement and realizability, since subset inclusion alone admits an impossible or idle child contract.
For several receivers, give each the shared purpose plus its own obligation and resource share, and state the environment and coordination assumptions under which their contracts compose to the mission; replication never multiplies an authority or resource grant, and disjoint files alone do not establish safe composition.
For several intenders, apply their authorized combination and conflict procedure.
Intersecting every proposal, counting copies of one principal, or choosing the most ambitious statement creates no authority; where obligations conflict, isolate the conflicting core, continue the compatible authorized work, and surface the conflict to whoever may decide it.
For a round designated as blind independent discovery, give every peer the same primary facts and prompt without your conclusions, preserve your own draft before you see theirs, and disclose any earlier exposure; cross-review rounds deliberately exchange conclusions under their owning protocol.
Where your project or tools have a procedure for such rounds, it owns sealing drafts and the rounds; [intent-first](../../intent-first/SKILL.md)'s step 3 is one, for an independent blind formalization of a Lean intent record.
