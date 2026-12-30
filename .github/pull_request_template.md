<!-- Replace this comment with one short paragraph that says what this change does and why, written for a reader who was not part of the work; this description becomes the change's commit message when it lands. Then fill every section below. Keep each of the four top-level headings, with the same text and in the same order, even where a section has nothing to report, and say so in that section instead. -->

# Intent accounting

<!-- Replace this comment with what the change rests on, in plain words, as five labelled parts:
- Intent properties: ONLY top-level properties stated in INTENT.md that this change depends on or affects; trace any lower-level SPEC.md, IntentRecord, SECURITY.md, or CONTRIBUTING.md invariant back to the INTENT.md property it realizes, and update INTENT.md first if the change adds or alters a top-level guarantee.
- Formal claims: the theorems, types or checks in the code that express each of those properties, named so that a reader can find them.
- Trusted base: the assumptions the change relies on that nothing in the code proves, such as a fact about another system, a hypothesis taken on trust or a tool's documented behaviour, each with the reason it is trusted.
- Shrinking the trusted base: which of the properties above still rest on those assumptions, and where proving them would remove the need to trust them.
- Specification consequences: for every derived lower-level contract below INTENT.md (including SPEC.md and IntentRecord) that the change adds or changes, what it requires, what it allows and what it rules out, each with an example, and what it leaves unsaid; write "None" when the change adds or changes no specification.
-->

# Decisions

<!-- Replace this comment with one line for each decision the change made that a later reader might question or want to reverse: the choice, the alternatives set aside and the reason. Include every place where the change builds something narrower, wider or different from what was asked, with the reason for the difference. Write "None" if the change made no such decision. -->

# Accepted risk

<!-- Replace this comment with each known risk the change leaves open on purpose: a failure it does not guard against, a review finding judged not to block, a check it did not run or an assumption it did not verify. For each, say what could go wrong, why accepting it costs less than guarding against it (a failure that is cheap and easy to undo usually does), and what would make it worth closing. Write "None" if the change leaves no known risk open. -->

# Root cause (defect fixes only)

<!-- This section applies only to a change that fixes a defect: a reported bug, an incident, a failure of the process or the tooling, or a review finding against earlier work. For any other change, replace this comment with: Not a defect fix.
For a defect fix, replace this comment with five labelled parts:
- Failed intent property: the INTENT.md property that failed.
- Contract: the executable contract that should have made the failure impossible (a proof, a type, a construction that makes the failure unrepresentable, or a check that fails on a new instance), and where this change adds it.
- Assumption: where the earlier reasoning relied on an assumption instead of that contract.
- Class: the class the defect belongs to, the search that looked for its other members (the command run or the inventory read) and every member found, each fixed here, filed as an issue of its own or listed under Accepted risk.
- Chain: why the class could arise unnoticed, traced link by link from the original intent through the specification, design, code and checks to the instructions and tools that produced them, until a link that can be changed; then the change made to that link, or the change handed to whoever owns it.
-->
