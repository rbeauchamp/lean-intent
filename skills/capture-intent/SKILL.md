---
name: capture-intent
description: >-
  Load before creating, changing, relaying, or recovering an operative account of intent, whoever originated it: accepting a commitment that must survive the conversation, writing or amending a brief, charter, project intent document, the pipeline intent, or an issue, pull request, comment or backlog note that records or changes intent, giving a fixer, sub-agent or collaborator model instructions that carry intent, and answering a decision that changes what makes the work acceptable.
  Also load before acting on newly conveyed or corrected intent whose meaning depends on earlier context (an acknowledgment, a correction, or a reference such as "the second proposal"), even when nothing durable is written, and on /capture-intent.
  Mechanical lookups, conversation that relies on no new or corrected intent, and an unchanged retransmission of an already checked account to the same authorized receiver do not load it.
user-invocable: true
---

# capture-intent

This skill turns intent into a standalone, checkable account that another receiver can act on without the conversation it came from: what is wanted and why, the authority behind it, and what remains undecided.
It applies to every intender and receiver—human or agent.

A proof that an implementation conforms to its specification does not, by itself, establish that the specification expresses the intender's end.
An explicitly authoritative formal object fixes the operative end under its declared interpretation; its authority, interpretation, consistency with other obligations, and link to the implementation still have to be established.
Capture is where intent enters the work, and this skill keeps that entry small, faithful, and checkable.

Other owners: project and harness instructions govern precedence between conflicting rules and tool mechanics; for Lean intent records, [intent-first](../intent-first/SKILL.md) owns formal record obligations and Step 4 attribution.

## Choose the depth first

Choose depth by what rests on the intent and how costly a misreading is to undo, never by message length:

- **Quick and reversible:** a small commitment (such as acting on "use the second proposal", a backlog note, or a wording change). Resolve referents, write anything durable so it stands alone, act, and report in one line.
- **Task:** anything written into a brief, charter, steer, decision answer, issue, pull request, or pipeline intent. Apply the core procedure before anything relies on the account.
- **Foundational:** a project's purpose, standing rule, or shared architecture. Apply the core procedure and actively attack the account's boundaries, failure modes, and feasibility yourself; do not insert a mandatory owner-confirmation pause when existing intent, docs, and prior direction settle the intent.

When unsure between two depths, spend more of the receiver's effort (reading, checking), never more of the intender's attention.

## Core procedure

1. **Establish the sources and authority.**
   Identify the intender, receiver, applicable authority, acceptance boundary, and current account being changed.
   Read the standing rules, project intent document (`INTENT.md`—or `MISSION.md` for open-ended grand-challenge scientific research programs, never both at the root; `VISION.md` is retired), original statements, corrections, and recorded decisions that govern the subject—not only the latest message.
   Follow decision-bearing references through their owners, record any missing or unreadable material source, and never treat an empty search as proof that no decision exists.
   Reuse a basis already read in this session while it is unchanged.

2. **Resolve meaning in context.**
   Resolve acknowledgments ("yes", "agreed", "option 2", "the approach we discussed") against the exact thing accepted, and corrections against the statement changed, writing the substance out; if a referent cannot be recovered, record it under `Open:` rather than guessing.
   A proposal, recommendation, report, or review finding is evidence, not authorization, until the intender adopts it or an existing grant lets the receiver decide it.
   Preserve each example's role and force (required, excluded, illustrative, witness of a broader criterion, or member of an intentionally closed set) and each quantity's role (bound, target, forecast, horizon, or illustration).
   Never close a boundary the intender left open, or open one they closed.
   Ground vague acceptance terms in observables the intender would accept, labeling that grounding as an interpretation until adopted.
   Neither shrink ambition to fit expectations nor promote a premise or forecast into an established fact.

3. **Write one operative account per acceptance boundary.**
   State context and purpose first, then what must hold and what must not, then preferences and trade-offs.
   Write one coherent standalone account in your own words (not bare quotes, isolated sentences, or bare links) so a reader without the conversation understands both what is wanted and why; cite a source only where the text explains what it contributes.
   State each requirement by the criterion every member of its class meets over its whole intended domain, including required progress, so doing nothing or meeting only cited examples fails it; use a list as the boundary only when the intender meant a closed list.
   Include the substance of everything referenced (committed files, public issues, or formal imports the receiver can actually read may supply it; unavailable pointers may not).
   Keep what the intender stated, how you interpret it, and what you decided on their behalf strictly separate, and include two labeled lines:
   - `Open:` each genuinely unresolved question that could change the work, what depends on it, and who decides it; `none` when none is known.
   - `Sources:` where each commitment came from and the boundary or rationale it contributes, using only citation metadata authorized for the audience (in public text, e.g., role and date without revealing private details, while keeping exact provenance privately).

   Record a delegated decision in the account only when it changes acceptance conditions (including execution, resources, evidence, publication, or maintenance obligations), with its authority and reason; keep choices among already-permitted solutions as implementation rationale outside acceptance criteria.
   A child account written for a sub-delegated boundary does not amend the parent's.
   These labels make claims findable; they do not by themselves prove truth or completeness.

4. **Check fidelity in both directions, and feasibility.**
   Compare the account with its sources term by term, and for each requirement construct one case it must admit and one it must rule out:
   - **not weaker:** no softened obligation, added hedge, narrowed domain, shortened horizon, or quantifier ("every", "never", "100%") smoothed into an adjective;
   - **not stronger:** no unrequested generalization, sweep, or constraint presented as the intender's;
   - **not vacuous:** doing nothing, stalling, or meeting only cited examples fails it unless a justified no-op is intended.

   Record whether realizability is established, refuted, or unresolved under stated assumptions, keeping an infeasible or unresolved end at full strength beside the evidence.
   For defect fixes, derive obligations from causal origin rather than title or label.

5. **Persist, then pass it on.**
   Save the account and its provenance in their owning durable record before dispatch or any dependent effect (standing rules in agent instructions, project goals in `INTENT.md`—or `MISSION.md` for open-ended grand-challenge scientific research programs, never both at the root—task accounts in the task record; chat is never the sole copy).
   Keep the operative intent account separate from build instructions.
   Before dispatch or any steer, check every formalization, narrowing, widening, or deferral against the account; fix mismatches or amend the account first with authority and reason.
   Take a verifier's acceptance input (such as a validation pipeline's intent) losslessly from an identified saved revision through its owning interface—never from a lossy summary, truncation, or unreviewed expansion.
   Respect audience grants: publication needs its own grant, and private text never leaks into public artifacts.
   Raw communications remain authoritative where required; derived accounts live beside them without rewriting them.
   Give the next receiver the contract itself or a resolvable reference, and pass formal claims from scouts, reviewers, or collaborators as hypotheses to re-derive rather than settled intent.
   Delivery, receipt, understanding, authorization, and completion are distinct claims.

## Handing intent on

These rules stand alone so any receiver relaying intent onward (sub-agent instructions, fixer briefs, gate responses, issues, or PR descriptions) can apply them without loading the rest of this skill; launchers targeting agents without this skill carry this section verbatim.

Write an account at the next receiver's boundary and carry the end at full strength: weaken, hedge, or narrow no obligation, smooth no quantifier into an adjective, and present nothing the intender did not ask for as theirs.
State each requirement so doing nothing or meeting only cited examples fails it.
Preserve every example's role (required, excluded, illustrative, witness of a broader criterion, or closed set) and every quantity's role (bound, target, forecast, horizon, or illustration).
Keep owner-stated requirements, interpretations, and agent-decided choices strictly separate, and keep implementation choices out of acceptance criteria.
Attribute every direction honestly—what the intender stated, what was derived from it, or what a named agent decided on their behalf.
**Hard ban on synthetic intender/owner attribution:** never credit the intender with unconfirmed decisions or unseen consequences, and never create, edit, summarize, paraphrase, carry forward, or re-date an intender-attributed quote or log entry under the intender's name (such as a `by <owner>` entry in an `OwnersLog`) to satisfy a verification check.
Give the receiver the substance it needs rather than unreadable pointers, hand on external formal claims as hypotheses to re-derive, relay every constraint you cannot evaluate verbatim, keep private text and paths out of public artifacts, and pass pipeline intent through its owning interface rather than rewriting it downstream.

## Questions, consequences and unequal minds

**Act directly without mandatory confirmation pauses.**
Do not block building, proving, or merging waiting for explicit owner confirmation of a plain-English restatement, and never require a browser-comment URL or confirmation ceremony before proceeding.
Re-read existing intent documents (`INTENT.md`, or `MISSION.md` for open-ended grand-challenge scientific research programs), specs, and prior direction first; when they settle the work, decide, act, and report choices concisely with their reasons.
The intender holds intent at the level of the system's contract—preconditions on inputs, postconditions on outcomes and mission results, and invariants (for a detail a receiver invented, intent sits one level up in the purpose it serves); specifications of internal functions below that contract are the receiver's design, owned and revisable by the receiver while the contract holds.

**Ask the intender ONLY when:**
1. **Intent is genuinely ambiguous:** unresolved meaning or a real fork—not settled by existing intent, docs, or prior direction—whose branches materially change what the intender receives (two independent readings disagreeing on an outcome the intender cares about is a strong signal).
2. **An action crosses the 2-rule permanent floor:**
   - **Un-revertible doors:** irreversible real-world, external, or destructive effects (discarding unlanded work, history-destroying pushes, deleting data/repos, ungranted publishing/outreach/spending); exposing personal, private, or confidential data, credentials, or secrets; or contaminating blind/holdout evaluations;
   - **Weakening guarantees:** weakening or removing verification, formal proof, security guarantees, or a kept intender/owner requirement (including trading quality or guarantees for cost or speed).

When asking, ask one sharp plain-English question naming the ambiguity or boundary, each option's concrete consequences, and a guarantee-preserving recommendation with evidence, while continuing compatible work that does not depend on the answer.
Never recommend weakening a guarantee, check, or scope for speed when a mission-compliant path preserves all commitments.

**Keep attribution strictly honest.**
Silence is not confirmation, and a consequence the intender never saw is never their endorsement.
Every consequence carries one honest status:
- **confirmed by the intender:** explicitly stated or confirmed by the intender (cite where and when);
- **derived from the account:** entailed by what the intender stated under named assumptions (independent of whether the intender reviewed it);
- **decided on the intender's behalf:** settled by the agent within existing direction and project intent without crossing the 2-rule permanent floor (recorded with its reason tied to intent, never presented as the intender's own confirmation).

A consequence that contradicts existing owner intent is a defect in the specification to fix; a requirement the intender stated that the formal record does not yet entail is a gap to close, never a proved theorem.

**Capability and unequal minds.**
Capability does not confer authority: a more capable receiver preserves the given end, separates purpose from stated means, and discloses with evidence when an end is infeasible or a stated means defeats the purpose—recommending a correction while keeping the end intact.
Delegation does not lapse because a technical detail is complex, and incomprehension never creates consent; project consequential technical distinctions onto observable invariants, failure bounds, or verifier outputs the intender can inspect, naming any limit that remains.
A less capable receiver relays every constraint it cannot evaluate verbatim; before an irreversible effect or one nobody can check afterward, require evidence entailing the obligation under named trusted boundaries (such as an authorized checker's certificate), withholding only the uncertified effect if evidence is missing.
Present material alternatives and unequal evidence honestly rather than as peers.

## Revisions and source custody

Before revising an existing account, superseding an earlier requirement, transferring storage custody, or publishing a reduced public projection, read [references/revisions-and-handoffs.md#revisions-and-source-custody](references/revisions-and-handoffs.md#revisions-and-source-custody) in full.

## Formal and collective handoffs

Before handing off already-formal intent, coordinating multiple intenders or receivers, or running blind independent discovery rounds, read [references/revisions-and-handoffs.md#formal-and-collective-handoffs](references/revisions-and-handoffs.md#formal-and-collective-handoffs) in full.

## Honest closure

Label every claim honestly: constructed, mathematically argued, machine-checked, observed, assumed, or unresolved.
A field check, digest, manifest, or review verdict does not establish fidelity of meaning.
Identify enforcement boundaries by function through their owning interfaces (admission, revision, transfer, evidence acceptance, effect authorization), and never claim complete enforcement while another writer or handoff sits outside the contract.
Treat every demonstrated capture failure as a counterexample to the step that let it through: fix it within your authority or hand the exact change to that step's owner, recording it in the project's existing retrospective where configured without adding new ceremony.
