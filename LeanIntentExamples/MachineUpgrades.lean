module

public import LeanIntent.MachineDeclared

public section

namespace LeanIntentExamples.MachineUpgrades

open LeanIntent CoveredMachine

universe u

abbrev MemAlias (M : Type) := M

abbrev StepAlias (M : Type) := MemAlias M → Bool → Bool × MemAlias M

structure AliasAgent where
  Memory : Type
  initial : MemAlias Memory
  step : StepAlias Memory
  deriving LeanIntent.CoveredMachine

@[expose] def echoRecord : IntentRecord AliasAgent where
  shape := .value _
  dom := []
  props := [⟨"first output matches input", fun a => ∀ b, behaviourOf a [] b = b⟩]
  vocab := []

theorem alias_verdicts : MachineVerdicts echoRecord [false, false, true] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : behaviourOf w [] true = false := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : behaviourOf w [] false = true := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · refine ⟨⟨Unit, (), fun _ b => (b, ())⟩, rfl,
      ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩⟩
    obtain rfl := List.mem_singleton.mp hp
    intro b
    rfl

structure TaggedAgent (Tag : Type u) where
  Memory : Type
  initial : Memory
  step : Memory → Bool → Bool × Memory
  deriving LeanIntent.CoveredMachine

@[expose] def taggedEcho (Tag : Type u) : IntentRecord (TaggedAgent Tag) where
  shape := .value _
  dom := []
  props := [⟨"first output matches input", fun a => ∀ b, behaviourOf a [] b = b⟩]
  vocab := []

theorem tagged_verdicts (Tag : Type u) : MachineVerdicts (taggedEcho Tag) [false, false, true] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : behaviourOf w [] true = false := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : behaviourOf w [] false = true := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · refine ⟨⟨Unit, (), fun _ b => (b, ())⟩, rfl,
      ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩⟩
    obtain rfl := List.mem_singleton.mp hp
    intro b
    rfl

theorem tagged_verdicts_type1 : MachineVerdicts (taggedEcho Type) [false, false, true] :=
  tagged_verdicts Type

end LeanIntentExamples.MachineUpgrades
