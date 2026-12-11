module

public import LeanIntent.Execution
public import LeanIntent.Required

public section

namespace LeanIntentCLI

open LeanIntent

@[expose] def formatIdents (ids : List Ident) : String :=
  ", ".intercalate (ids.map (·.toString))

@[expose] def formatAsked : Confirmation.Asked → String
  | .restatement => "restatement"
  | .consequence name => s!"consequence {name.quote}"

@[expose] def formatConfirmationFinding : Confirmation.Finding → String
  | .noLog => "no `LeanIntent.OwnersLog` declaration found in the checked modules"
  | .severalLogs names => s!"multiple `LeanIntent.OwnersLog` declarations found: {", ".intercalate names}"
  | .unreadable idx => s!"owners' log statement at index {idx} failed exact grammar parsing"
  | .noOwners => "owners' log declares no owners statement"
  | .severalOwners ids => s!"owners' log has multiple owners declarations: {formatIdents ids}"
  | .foreign id => s!"owners' log statement {id.toString.quote} belongs to a different project"
  | .repeated id => s!"owners' log repeats statement id {id.toString.quote}"
  | .noDeliverable => "no `LeanIntent.Deliverable` declaration found in the checked modules"
  | .sourceless id => s!"counted answer {id.toString.quote} has an empty source"
  | .unanswered rec q older refused =>
    let olderNote := if older.isEmpty then "" else s!" (older revisions: {formatIdents older})"
    let refusedNote := if refused.isEmpty then "" else s!" (refused: {formatIdents refused})"
    s!"{rec}: {formatAsked q} has no confirming answer at the current revision{olderNote}{refusedNote}"
  | .declined rec q ids =>
    s!"{rec}: {formatAsked q} was declined by {formatIdents ids}"
  | .ownerUnrecorded rec ids =>
    s!"{rec}: explanation marks restatement unconfirmed despite owner answer(s) {formatIdents ids}"
  | .statusDisagrees rec cons ids =>
    s!"{rec}: consequence {cons.quote} status disagrees with owners' log answer(s) {formatIdents ids}"
  | .fork rec cons =>
    s!"{rec}: consequence {cons.quote} is an unresolved fork awaiting owner decision"
  | .unbacked rec cons stale =>
    let staleNote := if stale.isEmpty then "" else s!" (stale: {formatIdents stale})"
    s!"{rec}: kept answer {cons.quote} is not backed by a counted owners' log answer{staleNote}"
  | .unkept rec id =>
    s!"{rec}: counted owners' log answer {id.toString.quote} is not kept in Deliverable.answers"
  | .keptDisagrees rec cons =>
    s!"{rec}: shown status for {cons.quote} disagrees with Deliverable.answers"
  | .undeclared name =>
    s!"{name}: declaration claims settlement/confirmation outside any checked Deliverable"

@[expose] def formatImplementationFinding : Implementation.Finding → String
  | .noDeliverable => "no `LeanIntent.Deliverable` declaration found in the checked modules"
  | .unimplemented d => s!"deliverable {d} has neither an Implementation/ImplementationVia nor an AwaitingImplementation"
  | .several d vs => s!"deliverable {d} has multiple implementation records: {", ".intercalate (vs.map toString)}"
  | .untied v => s!"implementation record {v} does not name a checked deliverable"
  | .notConstant v => s!"implementation record {v} does not bind a bare constant subject"
  | .severalAwaiting d vs => s!"deliverable {d} has multiple AwaitingImplementation records: {", ".intercalate (vs.map toString)}"
  | .awaitingImplemented d vs => s!"deliverable {d} is implemented but still has unretired AwaitingImplementation: {", ".intercalate (vs.map toString)}"
  | .untiedAwaiting v => s!"AwaitingImplementation record {v} does not name a checked deliverable"

@[expose] def formatExecutionFinding : Execution.Finding → String
  | .noDeliverable => "no `LeanIntent.Deliverable` declaration found in the checked modules"
  | .untied c => s!"Runs claim {c} does not name a checked deliverable"
  | .unknownExecutable c exe => s!"Runs claim {c} names unknown executable {exe}"
  | .noEntryPoint exe root => s!"executable {exe} (root {root}) has no `main` entry point"
  | .unimplemented d exe => s!"deliverable {d} claimed by executable {exe} has no recorded implementation"
  | .unreached d exe impl => s!"executable {exe} does not reach compiled IR of {impl.module}.{impl.name} for deliverable {d}"
  | .idleExecutable exe => s!"strict mode: executable {exe} is claimed by no Runs declaration (and is not in --exempt)"
  | .deliverableNotRun d => s!"strict mode: deliverable {d} is claimed by no Runs declaration"
  | .noncomputableSubject d exe impl => s!"strict mode: deliverable {d} claimed by {exe} binds noncomputable subject {impl.module}.{impl.name}"
  | .unknownExemption exe => s!"strict mode: --exempt entry {exe} does not match any package executable"
  | .duplicateExemption exe => s!"strict mode: --exempt repeats executable {exe}"
  | .claimedExemption c exe => s!"strict mode: --exempt executable {exe} is also claimed by Runs declaration {c}"

@[expose] def formatRequiredFinding (f : Required.Finding) : String :=
  f.message

@[expose] def formatCheckSummary (modCount delivCount : Nat) (confCount? : Option Nat)
    (implCount awaitCount reqCount auditCount execCount axCount : Nat) : String :=
  match confCount? with
  | some confCount =>
    s!"lean-intent check ok: modules={modCount} deliverables={delivCount} confirmed_answers={confCount} implemented={implCount} awaiting={awaitCount} required_theorems={reqCount} code_audited={auditCount} executed={execCount} axiom_checked={axCount}"
  | none =>
    s!"lean-intent check ok: modules={modCount} deliverables={delivCount} confirmation=skipped implemented={implCount} awaiting={awaitCount} required_theorems={reqCount} code_audited={auditCount} executed={execCount} axiom_checked={axCount} (no OwnersLog; pass --require-confirmation to enforce)"

end LeanIntentCLI
