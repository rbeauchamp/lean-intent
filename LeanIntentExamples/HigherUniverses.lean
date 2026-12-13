module

public import LeanIntent.BehaviourDeclared
public import LeanIntent.StructureDeclared

public section

namespace LeanIntentExamples.HigherUniverses

open LeanIntent CoveredBehaviour

universe u v w

structure BigAgent : Type (u + 1) where
  Memory : Type u
  initial : Memory
  act : Memory → Bool → Bool × Memory
  deriving LeanIntent.CoveredBehaviour

@[expose] def bigEcho : IntentRecord BigAgent.{1} where
  shape := .value _
  dom := []
  props := [⟨"first output matches input", fun a => ∀ b, readingOf a [] b = b⟩]
  vocab := []

theorem bigAgent_verdicts : BehaviourVerdicts bigEcho [false, false, true] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = false := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [] false = true := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · refine ⟨⟨PUnit, PUnit.unit, fun _ b => (b, PUnit.unit)⟩, rfl,
      ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩⟩
    obtain rfl := List.mem_singleton.mp hp
    intro b
    rfl

theorem bigAgent_possibilities :
    behaviourPossibilities bigAgent_verdicts =
      [behaviourConsequence BigAgent.{1} ⟨2, by decide⟩] :=
  rfl

@[expose] def bigPerInput : Pair BigAgent.{1} :=
  ⟨ULift.{2} Bool, fun _ => True, fun b a => readingOf a [] b.down = b.down⟩

theorem bigPerInput_witnesses :
    BehaviourWitnessVerdicts bigPerInput
      [false, true, true, true, false, false, true, true, true, true, true, true] := by
  let constBig (o : Bool) : BigAgent.{1} := ⟨PUnit, PUnit.unit, fun _ _ => (o, PUnit.unit)⟩
  let echoBig : BigAgent.{1} := ⟨PUnit, PUnit.unit, fun _ b => (b, PUnit.unit)⟩
  refine ⟨fun h => Bool.noConfusion (h (constBig false) ⟨true⟩ trivial),
    fun x _ => ⟨constBig x.down, ⟨x.down, rfl⟩, rfl⟩,
    fun x _ => ⟨echoBig, fun _ _ => rfl, rfl⟩,
    fun x _ => ⟨constBig x.down, fun _ _ _ => rfl, rfl⟩,
    fun ⟨w, hi, hm⟩ => by
      have h : readingOf w [] true = true := hm ⟨true⟩ trivial
      have h' : readingOf w [] true = false := congrFun (congrFun hi []) true
      rw [h'] at h
      exact Bool.noConfusion h,
    fun ⟨w, hi, hm⟩ => by
      have h : readingOf w [] false = false := hm ⟨false⟩ trivial
      have h' : readingOf w [] false = true := congrFun (congrFun hi []) false
      rw [h'] at h
      exact Bool.noConfusion h,
    ⟨echoBig, rfl, fun _ _ => rfl⟩,
    fun x _ => ⟨constBig x.down, fun _ _ _ => rfl, rfl⟩,
    fun x _ => ⟨constBig x.down, fun _ _ _ => rfl, rfl⟩,
    fun x _ => ⟨echoBig, fun xs ys e => by
      obtain ⟨_, i₁, ⟨⟩⟩ := xs
      obtain ⟨_, i₂, ⟨⟩⟩ := ys
      change i₁ = i₂ at e
      exact e, rfl⟩,
    fun x _ => ⟨constBig x.down, ⟨x.down, fun _ _ => rfl⟩, rfl⟩,
    fun x _ => ⟨constBig x.down, ⟨fun _ => x.down, fun _ _ => rfl⟩, rfl⟩,
    trivial⟩

structure BoundedAgent where
  tag : String
  Memory : Type
  initial : Memory
  step : Memory → Bool → Bool × Memory
  lawful : (step initial true).1 = (step initial true).1
  deriving LeanIntent.CoveredBehaviour

@[expose] def boundedMustFlip : IntentRecord BoundedAgent where
  shape := .value _
  dom := []
  props := [⟨"first output negates input", fun a => ∀ b, readingOf a [] b = !b⟩]
  vocab := []

theorem bounded_verdicts : BehaviourVerdicts boundedMustFlip [false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [] false = false := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h

structure MooreSwitch : Type (u + 1) where
  State : Type u
  initial : State
  step : State → Bool → State
  out : State → Bool
  deriving LeanIntent.CoveredBehaviour

@[expose] def mooreLastBit : IntentRecord MooreSwitch.{1} where
  shape := .value _
  dom := []
  props := [⟨"after one input, output equals that input", fun m => ∀ b, readingOf m [b] = b⟩]
  vocab := []

theorem moore_verdicts : BehaviourVerdicts mooreLastBit [false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [true] = false := congrFun hi [true]
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [false] = true := congrFun hi [false]
    rw [h'] at h
    exact Bool.noConfusion h

theorem moore_whole_witnesses :
    BehaviourWitnessVerdicts (Pair.whole mooreLastBit ⟨"after one input, output equals that input",
        fun m => ∀ b, readingOf m [b] = b⟩)
      [false, false, false, false, false, false, false] := by
  let constMoore (o : Bool) : MooreSwitch.{1} := ⟨PUnit, PUnit.unit, fun _ _ => PUnit.unit, fun _ => o⟩
  have dom : mooreLastBit.Dom (constMoore false) := fun _ hd => nomatch hd
  refine ⟨fun h => Bool.noConfusion (h (constMoore false) PUnit.unit trivial dom true),
    fun h => ?_,
    fun ⟨w, hi, hm⟩ => ?_,
    fun ⟨w, hi, hm⟩ => ?_,
    fun h => ?_,
    fun h => ?_,
    fun h => ?_,
    trivial⟩
  · obtain ⟨w, ⟨v, hv⟩, hr⟩ := h PUnit.unit trivial
    have h0 := hr (fun _ hd => nomatch hd) false
    have h1 := hr (fun _ hd => nomatch hd) true
    have e0 : readingOf w [false] = v := congrFun hv [false]
    have e1 : readingOf w [true] = v := congrFun hv [true]
    rw [e0] at h0
    rw [e1, h0] at h1
    exact Bool.noConfusion h1
  · have h := hm PUnit.unit trivial (fun _ hd => nomatch hd) true
    have h' : readingOf w [true] = false := congrFun hi [true]
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm PUnit.unit trivial (fun _ hd => nomatch hd) false
    have h' : readingOf w [false] = true := congrFun hi [false]
    rw [h'] at h
    exact Bool.noConfusion h
  · obtain ⟨w, hk, hr⟩ := h PUnit.unit trivial
    have h0 := hr (fun _ hd => nomatch hd) false
    have h1 := hr (fun _ hd => nomatch hd) true
    have eq := hk ([false], ()) ([true], ()) rfl
    change readingOf w [false] = readingOf w [true] at eq
    rw [h0, h1] at eq
    exact Bool.noConfusion eq
  · obtain ⟨w, ⟨o, ho⟩, hr⟩ := h PUnit.unit trivial
    have h0 := hr (fun _ hd => nomatch hd) false
    have h1 := hr (fun _ hd => nomatch hd) true
    rw [ho [false]] at h0
    rw [ho [true], h0] at h1
    exact Bool.noConfusion h1
  · obtain ⟨w, ⟨f, hf⟩, hr⟩ := h PUnit.unit trivial
    have h0 := hr (fun _ hd => nomatch hd) false
    have h1 := hr (fun _ hd => nomatch hd) true
    rw [hf [false]] at h0
    rw [hf [true]] at h1
    simp only [List.length_singleton] at h0 h1
    rw [h0] at h1
    exact Bool.noConfusion h1

structure MultiObsMoore where
  State : Type
  initial : State
  step : State → Bool → State
  led : State → Bool
  ready : State → Bool
  deriving LeanIntent.CoveredBehaviour

@[expose] def multiObsRecord : IntentRecord MultiObsMoore where
  shape := .value _
  dom := []
  props := [⟨"after one input, outputs differ by input",
    fun m => (readingOf m [false]).1 = false ∧ (readingOf m [true]).1 = true⟩]
  vocab := []

theorem multiObs_verdicts : BehaviourVerdicts multiObsRecord [false, false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_,
    fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := (hm.2 _ (List.mem_singleton_self _)).2
    have h' : readingOf w [true] = (false, false) := congrFun hi [true]
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := (hm.2 _ (List.mem_singleton_self _)).2
    have h' : readingOf w [true] = (false, true) := congrFun hi [true]
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have h' : readingOf w [false] = (true, false) := congrFun hi [false]
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have h' : readingOf w [false] = (true, true) := congrFun hi [false]
    rw [h'] at h
    exact Bool.noConfusion h

structure PulseStream : Type (u + 1) where
  Memory : Type u
  initial : Memory
  tick : Memory → Bool × Memory
  deriving LeanIntent.CoveredBehaviour

@[expose] def alternating : IntentRecord PulseStream.{1} where
  shape := .value _
  dom := []
  props := [⟨"alternates between false and true on steps 0 and 1",
    fun p => readingOf p 0 = false ∧ readingOf p 1 = true⟩]
  vocab := []

theorem pulse_verdicts : BehaviourVerdicts alternating [false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := (hm.2 _ (List.mem_singleton_self _)).2
    have h' : readingOf w 1 = false := congrFun hi 1
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have h' : readingOf w 0 = true := congrFun hi 0
    rw [h'] at h
    exact Bool.noConfusion h

theorem pulse_witnesses_length :
    (behaviourWitnesses PulseStream.{1}).length = (witnesses (Nat → Bool)).length + 1 :=
  length_behaviourWitnesses _

structure ClockMoore where
  State : Type
  initial : State
  advance : State → State
  read : State → Bool
  deriving LeanIntent.CoveredBehaviour

@[expose] def clockAlt : IntentRecord ClockMoore where
  shape := .value _
  dom := []
  props := [⟨"step 0 is false and step 1 is true",
    fun c => readingOf c 0 = false ∧ readingOf c 1 = true⟩]
  vocab := []

theorem clockMoore_verdicts : BehaviourVerdicts clockAlt [false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := (hm.2 _ (List.mem_singleton_self _)).2
    have h' : readingOf w 1 = false := congrFun hi 1
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have h' : readingOf w 0 = true := congrFun hi 0
    rw [h'] at h
    exact Bool.noConfusion h

structure DualMemAgent where
  Fast : Type u
  Slow : Type v
  initFast : Fast
  initSlow : Slow
  step : Fast → Slow → Bool → Bool × Fast × Slow
  deriving LeanIntent.CoveredBehaviour

@[expose] def dualMustFlip : IntentRecord DualMemAgent.{1, 0} where
  shape := .value _
  dom := []
  props := [⟨"first output negates input", fun a => ∀ b, readingOf a [] b = !b⟩]
  vocab := []

theorem dualMem_verdicts : BehaviourVerdicts dualMustFlip [false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [] false = false := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h

structure PhasedAgent : Type (u + 1) where
  State : Nat → Type u
  initial : State 0
  step : (n : Nat) → State n → Bool → Bool × State (n + 1)
  deriving LeanIntent.CoveredBehaviour

@[expose] def phasedMustFlip : IntentRecord PhasedAgent.{1} where
  shape := .value _
  dom := []
  props := [⟨"first output negates input", fun a => ∀ b, readingOf a [] b = !b⟩]
  vocab := []

theorem phased_verdicts : BehaviourVerdicts phasedMustFlip [false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [] false = false := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h

structure KeyedAgent : Type (u + 1) where
  Slot : Bool → Type u
  initial : (b : Bool) → Slot b
  step : ((b : Bool) → Slot b) → Bool → Bool × ((b : Bool) → Slot b)
  deriving LeanIntent.CoveredBehaviour

@[expose] def keyedMustFlip : IntentRecord KeyedAgent.{0} where
  shape := .value _
  dom := []
  props := [⟨"first output negates input", fun a => ∀ b, readingOf a [] b = !b⟩]
  vocab := []

theorem keyed_verdicts : BehaviourVerdicts keyedMustFlip [false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · have h := hm.2 _ (List.mem_singleton_self _) false
    have h' : readingOf w [] false = false := congrFun (congrFun hi []) false
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h
  · have h := hm.2 _ (List.mem_singleton_self _) true
    have h' : readingOf w [] true = true := congrFun (congrFun hi []) true
    rw [h'] at h
    exact Bool.noConfusion h

structure System where
  State : Type u
  Percept : Type v
  Act : Type w
  initial : State
  percept : State → Percept
  step : State → Act → State
  deriving LeanIntent.CoveredStructure

@[expose] def responsiveSystem : IntentRecord System.{0, 0, 0} where
  shape := .value _
  dom := []
  props := [⟨"some two one-step actions reach different percepts and one changes state from initial",
    fun s => (∃ a₁ a₂ : s.Act, s.percept (s.step s.initial a₁) ≠ s.percept (s.step s.initial a₂)) ∧
      (∃ s₁ s₂ : s.State, ∃ a : s.Act, s.step s₁ a ≠ s.step s₂ a)⟩]
  vocab := []

theorem system_verdicts :
    StructureVerdicts responsiveSystem
      [false, false, false, false, false, false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_,
    fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_,
    fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi (w.step w.initial a₁) (w.step w.initial a₂))
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (congrArg w.percept (hi w.initial a₁ w.initial a₂))
  · obtain ⟨_, s₁, s₂, a, hne⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi s₁ a s₂)
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (congrArg w.percept (hi w.initial a₁ a₂))
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    have e1 : w.step w.initial a₁ = w.initial := hi w.initial a₁
    have e2 : w.step w.initial a₂ = w.initial := hi w.initial a₂
    rw [e1, e2] at hne
    exact hne rfl
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi [a₁] [a₂])
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi [a₁] [a₂] rfl)
  · obtain ⟨⟨a₁, a₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    have e1 : w.step w.initial a₁ = w.initial := hi [a₁]
    have e2 : w.step w.initial a₂ = w.initial := hi [a₂]
    rw [e1, e2] at hne
    exact hne rfl

theorem system_whole_witnesses :
    StructureWitnessVerdicts
      (Pair.whole responsiveSystem
        ⟨"some two one-step actions reach different percepts and one changes state from initial",
          fun s => (∃ a₁ a₂ : s.Act, s.percept (s.step s.initial a₁) ≠ s.percept (s.step s.initial a₂)) ∧
            (∃ s₁ s₂ : s.State, ∃ a : s.Act, s.step s₁ a ≠ s.step s₂ a)⟩)
      (List.replicate 17 false) := by
  let trivSys : System.{0, 0, 0} := ⟨Unit, Unit, Unit, (), fun _ => (), fun _ _ => ()⟩
  have hNo : ∀ c ∈ structDegenerate System.{0, 0, 0}, ¬ c.Meets responsiveSystem :=
    (structMetBy_eq_nil_iff system_verdicts).mp rfl
  have notFixed : ∀ c ∈ structDegenerate System.{0, 0, 0},
      ¬ (StructWitness.fixed c).Meets
        (Pair.whole responsiveSystem
          ⟨"some two one-step actions reach different percepts and one changes state from initial",
            fun s => (∃ a₁ a₂ : s.Act, s.percept (s.step s.initial a₁) ≠ s.percept (s.step s.initial a₂)) ∧
              (∃ s₁ s₂ : s.State, ∃ a : s.Act, s.step s₁ a ≠ s.step s₂ a)⟩) := by
    intro c hc ⟨w, hi, hm⟩
    exact hNo c hc ⟨w, hi, ⟨(fun _ hd => nomatch hd), fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      exact hm PUnit.unit trivial (fun _ hd => nomatch hd)⟩⟩
  have notPer : ∀ c ∈ structDegenerate System.{0, 0, 0},
      ¬ (StructWitness.perInput c).Meets
        (Pair.whole responsiveSystem
          ⟨"some two one-step actions reach different percepts and one changes state from initial",
            fun s => (∃ a₁ a₂ : s.Act, s.percept (s.step s.initial a₁) ≠ s.percept (s.step s.initial a₂)) ∧
              (∃ s₁ s₂ : s.State, ∃ a : s.Act, s.step s₁ a ≠ s.step s₂ a)⟩) := by
    intro c hc h
    obtain ⟨w, hi, hp⟩ := h PUnit.unit trivial
    exact notFixed c hc ⟨w, hi, fun _ _ => hp⟩
  rw [structureWitnessVerdicts_correct]
  refine ⟨rfl, fun i hb hd => ?_⟩
  simp only [List.getElem_replicate, Bool.false_eq_true, false_iff]
  have hmem : (structWitnesses System.{0, 0, 0})[i] ∈ structWitnesses System.{0, 0, 0} :=
    List.getElem_mem hd
  rcases (mem_structWitnesses_iff _).mp hmem with h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · rw [h]
    intro hv
    obtain ⟨⟨_, _, hne⟩, _⟩ := hv trivSys PUnit.unit trivial (fun _ hd => nomatch hd)
    exact hne rfl
  · rw [h]
    exact notFixed c hc
  · rw [h]
    exact notPer c hc

@[expose] def weakSystem : IntentRecord System.{0, 0, 0} where
  shape := .value _
  dom := []
  props := [⟨"some state varies under actions (even if unreachable)",
    fun s => ∃ st : s.State, ∃ a₁ a₂ : s.Act, s.percept (s.step st a₁) ≠ s.percept (s.step st a₂)⟩]
  vocab := []

@[expose] def unreachableTrap : System.{0, 0, 0} where
  State := Bool
  Percept := Bool
  Act := Bool
  initial := false
  percept := id
  step := fun s a => if s then a else false

theorem unreachableTrap_meets_reachableConst :
    StructCheck.reachableConst.Meets weakSystem := by
  have stay : ∀ h : List Bool, List.foldl unreachableTrap.step false h = false := by
    intro h
    induction h with
    | nil => rfl
    | cons a rest ih => simpa [List.foldl_cons, unreachableTrap] using ih
  refine ⟨unreachableTrap, ?_, ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩⟩
  · intro h₁ h₂
    change unreachableTrap.percept (List.foldl unreachableTrap.step false h₁) =
      unreachableTrap.percept (List.foldl unreachableTrap.step false h₂)
    rw [stay h₁, stay h₂]
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨true, false, true, Bool.noConfusion⟩

structure PureStepper : Type (u + 1) where
  State : Type u
  initial : State
  step : State → Bool → State
  deriving LeanIntent.CoveredStructure

@[expose] def activeStepper : IntentRecord PureStepper.{1} where
  shape := .value _
  dom := []
  props := [⟨"first step distinguishes false and true and depends on state",
    fun p => p.step p.initial false ≠ p.step p.initial true ∧
      ∃ s₁ s₂, p.step s₁ false ≠ p.step s₂ false⟩]
  vocab := []

theorem pureStepper_verdicts :
    StructureVerdicts activeStepper [false, false, false, false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_,
    fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · exact (hm.2 _ (List.mem_singleton_self _)).1 (hi w.initial false w.initial true)
  · obtain ⟨_, s₁, s₂, hne⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi s₁ false s₂)
  · exact (hm.2 _ (List.mem_singleton_self _)).1 (hi w.initial false true)
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have e0 : w.step w.initial false = w.initial := hi w.initial false
    have e1 : w.step w.initial true = w.initial := hi w.initial true
    rw [e0, e1] at h
    exact h rfl
  · exact (hm.2 _ (List.mem_singleton_self _)).1 (hi [false] [true] rfl)
  · have h := (hm.2 _ (List.mem_singleton_self _)).1
    have e0 : w.step w.initial false = w.initial := hi [false]
    have e1 : w.step w.initial true = w.initial := hi [true]
    rw [e0, e1] at h
    exact h rfl

structure RawMachine (n : Nat) where
  Memory : Type
  initial : Memory
  step : Memory → Fin n → Bool × Memory
  deriving LeanIntent.CoveredStructure

theorem rawMachine_deg_ne_nil (n : Nat) : structDegenerate (RawMachine n) ≠ [] :=
  structDegenerate_ne_nil (RawMachine n)

structure IndexedSystem : Type (u + 1) where
  Carrier : Nat → Type u
  init : Carrier 0
  step : (n : Nat) → Carrier n → Carrier (n + 1)
  observe : (n : Nat) → Carrier n → Bool
  deriving LeanIntent.CoveredStructure

@[expose] def sensitiveIndexed : IntentRecord IndexedSystem.{0} where
  shape := .value _
  dom := []
  props := [⟨"step and observe both depend on state",
    fun s => (∃ n, ∃ c₁ c₂ : s.Carrier n, s.step n c₁ ≠ s.step n c₂) ∧
      (∃ n, ∃ c₁ c₂ : s.Carrier n, s.observe n c₁ ≠ s.observe n c₂)⟩]
  vocab := []

theorem indexedSystem_verdicts :
    StructureVerdicts sensitiveIndexed [false, false, false] := by
  refine ⟨fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, fun ⟨w, hi, hm⟩ => ?_, trivial⟩
  · obtain ⟨⟨n, c₁, c₂, hne⟩, _⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi n c₁ c₂)
  · obtain ⟨_, n, c₁, c₂, hne⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi n c₁ n c₂)
  · obtain ⟨_, n, c₁, c₂, hne⟩ := hm.2 _ (List.mem_singleton_self _)
    exact hne (hi n c₁ c₂)

private structure HiddenMoore where
  State : Type
  initial : State
  step : State → Bool → State
  out : State → Bool
  deriving LeanIntent.CoveredBehaviour

private theorem hiddenMoore_obs (m : HiddenMoore) :
    readingOf m [] = m.out m.initial := rfl

private structure HiddenSystem where
  State : Type
  Act : Type
  initial : State
  step : State → Act → State
  deriving LeanIntent.CoveredStructure

private theorem hiddenSystem_ne_nil : structDegenerate HiddenSystem ≠ [] :=
  structDegenerate_ne_nil HiddenSystem

end LeanIntentExamples.HigherUniverses
