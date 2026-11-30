module

public import LeanIntent.Implementation
public import LeanIntentExamples.Awaiting
public import LeanIntentExamples.Execution
public import LeanIntentExamples.Required
import all Init.Prelude

public section

namespace LeanIntentExamples.ImplementationVia

open LeanIntent LeanIntent.Implementation LeanIntentExamples.Sorting
  LeanIntentExamples.Confirmation LeanIntentExamples.Implementation

@[expose] def sortArray (a : Array Int) : Array Int := (a.toList.mergeSort le).toArray

@[expose] def arrayView (f : Array Int → Array Int) (l : List Int) : List Int :=
  (f l.toArray).toList

@[expose] def ArraySpec (f : Array Int → Array Int) : Prop :=
  ∀ a, f a = (a.toList.mergeSort le).toArray

theorem arraySpec_refines : Refines sorting arrayView ArraySpec := by
  intro f hf _
  have heq : arrayView f = sortProgram := by
    funext l
    simp only [arrayView, sortProgram, hf l.toArray, List.toList_toArray]
  rw [heq]
  exact sortProgram_meets.2

@[expose] def sortingImplementationVia : ImplementationVia sortingDeliverable arrayView :=
  ImplementationVia.ofRefines sortArray arraySpec_refines (fun _ => rfl)
    (sorting.dom_of_nil rfl _)

@[expose] def nilArray : Array Int → Array Int := fun _ => #[]

theorem nilArray_view : arrayView nilArray = nilSort := rfl

theorem nilArray_unrecordable :
    ¬ ∃ v : ImplementationVia sortingDeliverable arrayView, v.subject = nilArray :=
  ImplementationVia.refutes (nilArray_view.symm ▸ sorting_refutes_nilSort)

theorem arrayView_nonConstant :
    arrayView nilArray ≠ arrayView sortingImplementationVia.subject :=
  sortingImplementationVia.nonConstant_of_refuted (nilArray_view.symm ▸ sorting_refutes_nilSort)

theorem vacuousDomVia_unrecordable {A : Type} {d : Deliverable (List Int → List Int)}
    (hd : d.record = contraDom) (view : A → List Int → List Int) (a : A) :
    ¬ ∃ v : ImplementationVia d view, v.subject = a :=
  fun h => (hd ▸ (ImplementationVia.exists_iff.mp h).1) _ (List.mem_singleton.mpr rfl)

@[expose] def polySort {α : Type} (cmp : α → α → Bool) (l : List α) : List α :=
  l.mergeSort cmp

@[expose] def polyView (f : {α : Type} → (α → α → Bool) → List α → List α) :
    List Int → List Int :=
  f le

@[expose] def sortingImplementationPoly : ImplementationVia sortingDeliverable polyView where
  subject := @polySort
  meets := sortProgram_meets

theorem sortingVia_toImplementation_subject :
    sortingImplementationVia.toImplementation.subject = arrayView sortArray := rfl

theorem sortingVia_o2Run : O2Run sortingDeliverable.record :=
  sortingImplementationVia.o2Run

theorem sortingVia_not_idle : ¬ sortingDeliverable.record.shape.Idle (arrayView sortArray) :=
  sortingImplementationVia.not_idle sorting_o4

theorem sortingVia_eq_sortProgram : arrayView sortArray = sortProgram :=
  sortingImplementationVia.relates sorting_o5_eq sortProgram_meets

theorem sortingVia_entailed : arrayView sortArray = sort :=
  sortingImplementationVia.entailed (c := fun f => f = sort) (List.mem_singleton.mpr rfl)

@[expose] def arrayProgram : Constant := ⟨`LeanIntentExamples.ImplementationVia, ``sortArray⟩

@[expose] def viaEntry : Entry :=
  ⟨``sortingImplementationVia, some ``sortingDeliverable, some arrayProgram⟩

theorem viaImplemented : findings [``sortingDeliverable] [viaEntry] [] = [] := by
  decide +kernel

theorem viaImplemented_listed :
    (report [``sortingDeliverable] [viaEntry] []).implementations =
      [(``sortingDeliverable, ``sortingImplementationVia, arrayProgram)] := by
  decide +kernel

theorem viaAndDirect_several_refused :
    findings [``sortingDeliverable] [entry, viaEntry] [] =
      [.several ``sortingDeliverable [``sortingImplementation, ``sortingImplementationVia]] := by
  decide +kernel

theorem viaAwaitingImplemented_refused :
    findings [``sortingDeliverable] [viaEntry] [LeanIntentExamples.Awaiting.awaited] =
      [.awaitingImplemented ``sortingDeliverable [``LeanIntentExamples.Awaiting.sortingAwaiting]] := by
  decide +kernel

theorem viaRetired : findings [``sortingDeliverable] [viaEntry] [] = [] :=
  (replace_nil_iff (as₁ := []) (as₂ := []) (a := LeanIntentExamples.Awaiting.awaited) rfl rfl).mpr
    LeanIntentExamples.Awaiting.awaiting_accepted

theorem viaNotConstant_refused :
    findings [``sortingDeliverable] [{ viaEntry with subject := none }] [] =
      [.notConstant ``sortingImplementationVia] := by
  decide +kernel

@[expose] def arraySorter : Execution.Executable := ⟨`sorter, `Sorter, true, [arrayProgram]⟩

theorem viaStrictRuns :
    Execution.strictFindings [``sortingDeliverable] [(``sortingDeliverable, arrayProgram)] []
      [arraySorter] [LeanIntentExamples.Execution.claim] [] = [] := by
  decide +kernel

theorem viaStrictUnreached_refused :
    Execution.strictFindings [``sortingDeliverable] [(``sortingDeliverable, arrayProgram)] []
      [{ arraySorter with reaches := [] }] [LeanIntentExamples.Execution.claim] [] =
      [.unreached ``sortingDeliverable `sorter arrayProgram] := by
  decide +kernel

theorem viaStrictNoncomputable_refused :
    Execution.strictFindings [``sortingDeliverable] [(``sortingDeliverable, arrayProgram)] []
      [arraySorter] [LeanIntentExamples.Execution.claim] [arrayProgram] =
      [.noncomputableSubject ``sortingDeliverable `sorter arrayProgram] := by
  decide +kernel

@[expose] def viaBuilt : List Lean.Name :=
  `LeanIntentExamples.ImplementationVia :: LeanIntentExamples.Required.built

@[expose] def viaRequiredImpl : Required.ImplEntry :=
  ⟨`LeanIntentExamples.ImplementationVia, ``sortingImplementationVia, some ``sortingDeliverable⟩

theorem viaRequiredLocated :
    Required.findings viaBuilt [LeanIntentExamples.Required.deliverable] [viaRequiredImpl]
      [LeanIntentExamples.Required.entry] = [] := by
  decide +kernel

theorem viaO2RunDeferred_refused :
    Required.findings viaBuilt [LeanIntentExamples.Required.deliverable] [viaRequiredImpl]
      [{ LeanIntentExamples.Required.entry with o2Run := .deferred "awaiting implementation" }] =
      [.o2RunDeferred ``LeanIntentExamples.Required.sortingRequired ``sortingDeliverable] := by
  decide +kernel

end LeanIntentExamples.ImplementationVia
