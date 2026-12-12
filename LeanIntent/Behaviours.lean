module

public import LeanIntent.Machines

public section

namespace LeanIntent

universe u w

structure HigherMachine (I O : Type) : Type (u + 1) where
  Memory : Type u
  initial : Memory
  step : Memory → I → O × Memory

namespace HigherMachine

variable {I O : Type}

@[expose] def memoryAfter (m : HigherMachine.{u} I O) (h : List I) : m.Memory :=
  h.foldl (fun s i => (m.step s i).2) m.initial

@[expose] def behaviour (m : HigherMachine.{u} I O) (h : List I) (i : I) : O :=
  (m.step (m.memoryAfter h) i).1

theorem memoryAfter_nil (m : HigherMachine.{u} I O) : m.memoryAfter [] = m.initial := rfl

theorem memoryAfter_append_singleton (m : HigherMachine.{u} I O) (h : List I) (i : I) :
    m.memoryAfter (h ++ [i]) = (m.step (m.memoryAfter h) i).2 := by
  simp only [memoryAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[expose] def ofBehaviour (b : List I → I → O) : HigherMachine.{u} I O :=
  ⟨ULift.{u} (List I), ⟨[]⟩, fun h i => (b h.down i, ⟨h.down ++ [i]⟩)⟩

theorem memoryAfter_ofBehaviour (b : List I → I → O) (h : List I) :
    (ofBehaviour.{u} b).memoryAfter h = ⟨h⟩ := by
  have go : ∀ (h acc : List I),
      h.foldl (fun (s : ULift.{u} (List I)) i => ⟨s.down ++ [i]⟩) ⟨acc⟩ = ⟨acc ++ h⟩ := by
    intro h
    induction h with
    | nil => intro acc; simp
    | cons i h ih => intro acc; rw [List.foldl_cons, ih]; simp
  exact (go h []).trans (by simp)

theorem behaviour_ofBehaviour (b : List I → I → O) :
    (ofBehaviour.{u} b).behaviour = b := by
  funext h i
  simp only [behaviour, memoryAfter_ofBehaviour]
  rfl

@[expose] def clockedScript (s : Nat → O) : HigherMachine.{u} I O :=
  ⟨ULift.{u} Nat, ⟨0⟩, fun n _ => (s n.down, ⟨n.down + 1⟩)⟩

theorem memoryAfter_clockedScript (s : Nat → O) (h : List I) :
    (clockedScript.{u} s).memoryAfter h = ⟨h.length⟩ := by
  have go : ∀ (h : List I) (acc : Nat),
      h.foldl (fun (n : ULift.{u} Nat) _ => ⟨n.down + 1⟩) ⟨acc⟩ = ⟨acc + h.length⟩ := by
    intro h
    induction h with
    | nil => intro acc; rfl
    | cons i h ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_cons]
      dsimp only
      exact congrArg ULift.up (by omega)
  exact (go h 0).trans (congrArg ULift.up (Nat.zero_add _))

theorem behaviour_clockedScript (s : Nat → O) :
    (clockedScript.{u} s : HigherMachine.{u} I O).behaviour = fun h _ => s h.length := by
  funext h i
  simp only [behaviour, memoryAfter_clockedScript]
  rfl

@[expose] def OpenLoop (m : HigherMachine.{u} I O) : Prop :=
  ∃ (advance : m.Memory → m.Memory) (choose : m.Memory → O),
    ∀ s i, m.step s i = (choose s, advance s)

@[expose] def FixedInAdvance (m : HigherMachine.{u} I O) : Prop :=
  ∃ s : Nat → O, ∀ h i, m.behaviour h i = s h.length

@[expose] def ConstantAction (m : HigherMachine.{u} I O) : Prop :=
  ∃ o : O, ∀ h i, m.behaviour h i = o

theorem OpenLoop.fixedInAdvance {m : HigherMachine.{u} I O} (hm : m.OpenLoop) :
    m.FixedInAdvance := by
  obtain ⟨advance, choose, law⟩ := hm
  have shift : ∀ (n : Nat) (a : m.Memory), Nat.repeat advance n (advance a) =
      advance (Nat.repeat advance n a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; exact congrArg advance (ih a)
  have go : ∀ (h : List I) (acc : m.Memory),
      h.foldl (fun s i => (m.step s i).2) acc = Nat.repeat advance h.length acc := by
    intro h
    induction h with
    | nil => intro acc; rfl
    | cons i h ih => intro acc; rw [List.foldl_cons, law, ih, shift]; rfl
  have drift : ∀ h : List I, m.memoryAfter h = Nat.repeat advance h.length m.initial :=
    fun h => go h m.initial
  exact ⟨fun n => choose (Nat.repeat advance n m.initial), fun h i => by
    rw [behaviour, law, drift]⟩

theorem clockedScript_openLoop (s : Nat → O) :
    (clockedScript.{u} s : HigherMachine.{u} I O).OpenLoop :=
  ⟨fun n => ⟨n.down + 1⟩, fun n => s n.down, fun _ _ => rfl⟩

theorem fixedInAdvance_iff_script (m : HigherMachine.{u} I O) :
    m.FixedInAdvance ↔ ∃ s : Nat → O, m.behaviour = (clockedScript.{u} s).behaviour := by
  rw [show (∃ s : Nat → O, m.behaviour = (clockedScript.{u} s).behaviour) ↔
      ∃ s : Nat → O, m.behaviour = fun h _ => s h.length from
    exists_congr fun s => by rw [behaviour_clockedScript]]
  exact exists_congr fun s => ⟨fun h => funext fun l => funext fun i => h l i,
    fun h l i => congrFun (congrFun h l) i⟩

theorem ConstantAction.fixedInAdvance {m : HigherMachine.{u} I O} (hm : m.ConstantAction) :
    m.FixedInAdvance :=
  let ⟨o, h⟩ := hm
  ⟨fun _ => o, h⟩

end HigherMachine

structure MooreMachine (I O : Type) : Type (u + 1) where
  State : Type u
  initial : State
  step : State → I → State
  observe : State → O

namespace MooreMachine

variable {I O : Type}

@[expose] def stateAfter (m : MooreMachine.{u} I O) (h : List I) : m.State :=
  h.foldl m.step m.initial

@[expose] def behaviour (m : MooreMachine.{u} I O) (h : List I) : O :=
  m.observe (m.stateAfter h)

theorem stateAfter_nil (m : MooreMachine.{u} I O) : m.stateAfter [] = m.initial := rfl

theorem stateAfter_append_singleton (m : MooreMachine.{u} I O) (h : List I) (i : I) :
    m.stateAfter (h ++ [i]) = m.step (m.stateAfter h) i := by
  simp only [stateAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[expose] def ofBehaviour (b : List I → O) : MooreMachine.{u} I O :=
  ⟨ULift.{u} (List I), ⟨[]⟩, fun h i => ⟨h.down ++ [i]⟩, fun h => b h.down⟩

theorem stateAfter_ofBehaviour (b : List I → O) (h : List I) :
    (ofBehaviour.{u} b).stateAfter h = ⟨h⟩ := by
  have go : ∀ (h acc : List I),
      h.foldl (fun (s : ULift.{u} (List I)) i => ⟨s.down ++ [i]⟩) ⟨acc⟩ = ⟨acc ++ h⟩ := by
    intro h
    induction h with
    | nil => intro acc; simp
    | cons i h ih => intro acc; rw [List.foldl_cons, ih]; simp
  exact (go h []).trans (by simp)

theorem behaviour_ofBehaviour (b : List I → O) :
    (ofBehaviour.{u} b).behaviour = b := by
  funext h
  simp only [behaviour, stateAfter_ofBehaviour]
  rfl

@[expose] def clockedScript (s : Nat → O) : MooreMachine.{u} I O :=
  ⟨ULift.{u} Nat, ⟨0⟩, fun n _ => ⟨n.down + 1⟩, fun n => s n.down⟩

theorem stateAfter_clockedScript (s : Nat → O) (h : List I) :
    (clockedScript.{u} s).stateAfter h = ⟨h.length⟩ := by
  have go : ∀ (h : List I) (acc : Nat),
      h.foldl (fun (n : ULift.{u} Nat) _ => ⟨n.down + 1⟩) ⟨acc⟩ = ⟨acc + h.length⟩ := by
    intro h
    induction h with
    | nil => intro acc; rfl
    | cons i h ih =>
      intro acc
      rw [List.foldl_cons, ih, List.length_cons]
      dsimp only
      exact congrArg ULift.up (by omega)
  exact (go h 0).trans (congrArg ULift.up (Nat.zero_add _))

theorem behaviour_clockedScript (s : Nat → O) :
    (clockedScript.{u} s : MooreMachine.{u} I O).behaviour = fun h => s h.length := by
  funext h
  simp only [behaviour, stateAfter_clockedScript]
  rfl

@[expose] def OpenLoop (m : MooreMachine.{u} I O) : Prop :=
  ∃ advance : m.State → m.State, ∀ s i, m.step s i = advance s

@[expose] def FixedInAdvance (m : MooreMachine.{u} I O) : Prop :=
  ∃ s : Nat → O, ∀ h, m.behaviour h = s h.length

@[expose] def ConstantAction (m : MooreMachine.{u} I O) : Prop :=
  ∃ o : O, ∀ h, m.behaviour h = o

theorem OpenLoop.fixedInAdvance {m : MooreMachine.{u} I O} (hm : m.OpenLoop) :
    m.FixedInAdvance := by
  obtain ⟨advance, law⟩ := hm
  have shift : ∀ (n : Nat) (a : m.State), Nat.repeat advance n (advance a) =
      advance (Nat.repeat advance n a) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; exact congrArg advance (ih a)
  have go : ∀ (h : List I) (acc : m.State),
      h.foldl m.step acc = Nat.repeat advance h.length acc := by
    intro h
    induction h with
    | nil => intro acc; rfl
    | cons i h ih => intro acc; rw [List.foldl_cons, law, ih, shift]; rfl
  exact ⟨fun n => m.observe (Nat.repeat advance n m.initial), fun h => by
    rw [behaviour, stateAfter, go]⟩

theorem clockedScript_openLoop (s : Nat → O) :
    (clockedScript.{u} s : MooreMachine.{u} I O).OpenLoop :=
  ⟨fun n => ⟨n.down + 1⟩, fun _ _ => rfl⟩

theorem fixedInAdvance_iff_script (m : MooreMachine.{u} I O) :
    m.FixedInAdvance ↔ ∃ s : Nat → O, m.behaviour = (clockedScript.{u} s).behaviour := by
  rw [show (∃ s : Nat → O, m.behaviour = (clockedScript.{u} s).behaviour) ↔
      ∃ s : Nat → O, m.behaviour = fun h => s h.length from
    exists_congr fun s => by rw [behaviour_clockedScript]]
  exact exists_congr fun s => ⟨fun h => funext h, fun h l => congrFun h l⟩

theorem ConstantAction.fixedInAdvance {m : MooreMachine.{u} I O} (hm : m.ConstantAction) :
    m.FixedInAdvance :=
  let ⟨o, h⟩ := hm
  ⟨fun _ => o, h⟩

end MooreMachine

structure AutoMachine (O : Type) : Type (u + 1) where
  Memory : Type u
  initial : Memory
  step : Memory → O × Memory

namespace AutoMachine

variable {O : Type}

@[expose] def memoryAfter (m : AutoMachine.{u} O) (n : Nat) : m.Memory :=
  Nat.repeat (fun s => (m.step s).2) n m.initial

@[expose] def behaviour (m : AutoMachine.{u} O) (n : Nat) : O :=
  (m.step (m.memoryAfter n)).1

@[expose] def ofBehaviour (b : Nat → O) : AutoMachine.{u} O :=
  ⟨ULift.{u} Nat, ⟨0⟩, fun n => (b n.down, ⟨n.down + 1⟩)⟩

theorem memoryAfter_ofBehaviour (b : Nat → O) : (n : Nat) →
    (ofBehaviour.{u} b).memoryAfter n = ⟨n⟩
  | 0 => rfl
  | n + 1 => by
    have ih := memoryAfter_ofBehaviour b n
    change ((ofBehaviour.{u} b).step ((ofBehaviour.{u} b).memoryAfter n)).2 = ⟨n + 1⟩
    rw [ih]
    rfl

theorem behaviour_ofBehaviour (b : Nat → O) : (ofBehaviour.{u} b).behaviour = b := by
  funext n
  simp only [behaviour, memoryAfter_ofBehaviour]
  rfl

@[expose] def ConstantAction (m : AutoMachine.{u} O) : Prop :=
  ∃ o : O, ∀ n, m.behaviour n = o

end AutoMachine

structure AutoMooreMachine (O : Type) : Type (u + 1) where
  State : Type u
  initial : State
  step : State → State
  observe : State → O

namespace AutoMooreMachine

variable {O : Type}

@[expose] def stateAfter (m : AutoMooreMachine.{u} O) (n : Nat) : m.State :=
  Nat.repeat m.step n m.initial

@[expose] def behaviour (m : AutoMooreMachine.{u} O) (n : Nat) : O :=
  m.observe (m.stateAfter n)

@[expose] def ofBehaviour (b : Nat → O) : AutoMooreMachine.{u} O :=
  ⟨ULift.{u} Nat, ⟨0⟩, fun n => ⟨n.down + 1⟩, fun n => b n.down⟩

theorem stateAfter_ofBehaviour (b : Nat → O) : (n : Nat) →
    (ofBehaviour.{u} b).stateAfter n = ⟨n⟩
  | 0 => rfl
  | n + 1 => by
    have ih := stateAfter_ofBehaviour b n
    change (ofBehaviour.{u} b).step ((ofBehaviour.{u} b).stateAfter n) = ⟨n + 1⟩
    rw [ih]
    rfl

theorem behaviour_ofBehaviour (b : Nat → O) : (ofBehaviour.{u} b).behaviour = b := by
  funext n
  simp only [behaviour, stateAfter_ofBehaviour]
  rfl

@[expose] def ConstantAction (m : AutoMooreMachine.{u} O) : Prop :=
  ∃ o : O, ∀ n, m.behaviour n = o

end AutoMooreMachine

structure PhasedMachine (I O : Type) : Type (u + 1) where
  State : Nat → Type u
  initial : State 0
  step : (n : Nat) → State n → I → O × State (n + 1)

namespace PhasedMachine

variable {I O : Type}

@[expose] def runFrom (m : PhasedMachine.{u} I O) (n : Nat) (s : m.State n) : List I → I → O
  | [], i => (m.step n s i).1
  | x :: rest, i => m.runFrom (n + 1) (m.step n s x).2 rest i

@[expose] def behaviour (m : PhasedMachine.{u} I O) (h : List I) (i : I) : O :=
  m.runFrom 0 m.initial h i

@[expose] def ofBehaviour (b : List I → I → O) : PhasedMachine.{u} I O :=
  ⟨fun _ => ULift.{u} (List I), ⟨[]⟩, fun _ s i => (b s.down i, ⟨s.down ++ [i]⟩)⟩

theorem runFrom_ofBehaviour (b : List I → I → O) :
    ∀ (h : List I) (n : Nat) (acc : List I) (i : I),
      (ofBehaviour.{u} b).runFrom n ⟨acc⟩ h i = b (acc ++ h) i
  | [], _, acc, i => by simp [runFrom, ofBehaviour]
  | x :: rest, n, acc, i => by
    simpa [runFrom, ofBehaviour, List.append_assoc] using
      runFrom_ofBehaviour b rest (n + 1) (acc ++ [x]) i

theorem behaviour_ofBehaviour (b : List I → I → O) :
    (ofBehaviour.{u} b).behaviour = b := by
  funext h i
  exact (runFrom_ofBehaviour.{u} b h 0 [] i).trans (by simp)

@[expose] def clockedScript (s : Nat → O) : PhasedMachine.{u} I O :=
  ⟨fun _ => PUnit.{u + 1}, PUnit.unit, fun n _ _ => (s n, PUnit.unit)⟩

theorem runFrom_clockedScript (s : Nat → O) :
    ∀ (h : List I) (n : Nat) (i : I),
      (clockedScript.{u} s).runFrom n PUnit.unit h i = s (n + h.length)
  | [], n, _ => by simp [runFrom, clockedScript]
  | _ :: rest, n, i => by
    change (clockedScript.{u} s).runFrom (n + 1) PUnit.unit rest i = s (n + (rest.length + 1))
    rw [runFrom_clockedScript]
    congr 1
    omega

theorem behaviour_clockedScript (s : Nat → O) :
    (clockedScript.{u} s : PhasedMachine.{u} I O).behaviour = fun h _ => s h.length := by
  funext h i
  exact (runFrom_clockedScript.{u} s h 0 i).trans (congrArg s (Nat.zero_add _))

@[expose] def OpenLoop (m : PhasedMachine.{u} I O) : Prop :=
  ∃ (advance : (n : Nat) → m.State n → m.State (n + 1)) (choose : (n : Nat) → m.State n → O),
    ∀ n s i, m.step n s i = (choose n s, advance n s)

@[expose] def runAdvance {S : Nat → Type u}
    (advance : (n : Nat) → S n → S (n + 1)) (choose : (n : Nat) → S n → O)
    (n : Nat) (s : S n) : Nat → O
  | 0 => choose n s
  | k + 1 => runAdvance advance choose (n + 1) (advance n s) k

theorem OpenLoop.fixedInAdvance {m : PhasedMachine.{u} I O} (hm : m.OpenLoop) :
    ∃ s : Nat → O, ∀ h i, m.behaviour h i = s h.length := by
  obtain ⟨advance, choose, law⟩ := hm
  have go : ∀ (h : List I) (n : Nat) (s : m.State n) (i : I),
      m.runFrom n s h i = runAdvance advance choose n s h.length := by
    intro h
    induction h with
    | nil => intro n s i; simp [runFrom, runAdvance, law]
    | cons x rest ih =>
      intro n s i
      simp only [runFrom, law, List.length_cons, runAdvance, ih]
  exact ⟨fun k => runAdvance advance choose 0 m.initial k, fun h i => go h 0 m.initial i⟩

end PhasedMachine

structure PhasedMooreMachine (I O : Type) : Type (u + 1) where
  State : Nat → Type u
  initial : State 0
  step : (n : Nat) → State n → I → State (n + 1)
  observe : (n : Nat) → State n → O

namespace PhasedMooreMachine

variable {I O : Type}

@[expose] def runFrom (m : PhasedMooreMachine.{u} I O) (n : Nat) (s : m.State n) : List I → O
  | [] => m.observe n s
  | x :: rest => m.runFrom (n + 1) (m.step n s x) rest

@[expose] def behaviour (m : PhasedMooreMachine.{u} I O) (h : List I) : O :=
  m.runFrom 0 m.initial h

@[expose] def ofBehaviour (b : List I → O) : PhasedMooreMachine.{u} I O :=
  ⟨fun _ => ULift.{u} (List I), ⟨[]⟩, fun _ s i => ⟨s.down ++ [i]⟩, fun _ s => b s.down⟩

theorem runFrom_ofBehaviour (b : List I → O) :
    ∀ (h : List I) (n : Nat) (acc : List I),
      (ofBehaviour.{u} b).runFrom n ⟨acc⟩ h = b (acc ++ h)
  | [], _, acc => by simp [runFrom, ofBehaviour]
  | x :: rest, n, acc => by
    simpa [runFrom, ofBehaviour, List.append_assoc] using
      runFrom_ofBehaviour b rest (n + 1) (acc ++ [x])

theorem behaviour_ofBehaviour (b : List I → O) :
    (ofBehaviour.{u} b).behaviour = b := by
  funext h
  exact (runFrom_ofBehaviour.{u} b h 0 []).trans (by simp)

@[expose] def clockedScript (s : Nat → O) : PhasedMooreMachine.{u} I O :=
  ⟨fun _ => PUnit.{u + 1}, PUnit.unit, fun _ _ _ => PUnit.unit, fun n _ => s n⟩

theorem runFrom_clockedScript (s : Nat → O) :
    ∀ (h : List I) (n : Nat),
      (clockedScript.{u} s).runFrom n PUnit.unit h = s (n + h.length)
  | [], n => by simp [runFrom, clockedScript]
  | _ :: rest, n => by
    change (clockedScript.{u} s).runFrom (n + 1) PUnit.unit rest = s (n + (rest.length + 1))
    rw [runFrom_clockedScript]
    congr 1
    omega

theorem behaviour_clockedScript (s : Nat → O) :
    (clockedScript.{u} s : PhasedMooreMachine.{u} I O).behaviour = fun h => s h.length := by
  funext h
  exact (runFrom_clockedScript.{u} s h 0).trans (congrArg s (Nat.zero_add _))

@[expose] def OpenLoop (m : PhasedMooreMachine.{u} I O) : Prop :=
  ∃ advance : (n : Nat) → m.State n → m.State (n + 1), ∀ n s i, m.step n s i = advance n s

theorem OpenLoop.fixedInAdvance {m : PhasedMooreMachine.{u} I O} (hm : m.OpenLoop) :
    ∃ s : Nat → O, ∀ h, m.behaviour h = s h.length := by
  obtain ⟨advance, law⟩ := hm
  have go : ∀ (h : List I) (n : Nat) (s : m.State n),
      m.runFrom n s h = PhasedMachine.runAdvance advance m.observe n s h.length := by
    intro h
    induction h with
    | nil => intro n s; rfl
    | cons x rest ih =>
      intro n s
      simp only [runFrom, law, List.length_cons, PhasedMachine.runAdvance, ih]
  exact ⟨fun k => PhasedMachine.runAdvance advance m.observe 0 m.initial k, fun h => go h 0 m.initial⟩

end PhasedMooreMachine

structure PhasedAutoMachine (O : Type) : Type (u + 1) where
  State : Nat → Type u
  initial : State 0
  step : (n : Nat) → State n → O × State (n + 1)

namespace PhasedAutoMachine

variable {O : Type}

@[expose] def runFrom (m : PhasedAutoMachine.{u} O) (n : Nat) (s : m.State n) : Nat → O
  | 0 => (m.step n s).1
  | k + 1 => m.runFrom (n + 1) (m.step n s).2 k

@[expose] def behaviour (m : PhasedAutoMachine.{u} O) (n : Nat) : O :=
  m.runFrom 0 m.initial n

@[expose] def ofBehaviour (b : Nat → O) : PhasedAutoMachine.{u} O :=
  ⟨fun _ => PUnit.{u + 1}, PUnit.unit, fun n _ => (b n, PUnit.unit)⟩

theorem runFrom_ofBehaviour (b : Nat → O) :
    ∀ (k n : Nat), (ofBehaviour.{u} b).runFrom n PUnit.unit k = b (n + k)
  | 0, n => by simp [runFrom, ofBehaviour]
  | k + 1, n => by
    change (ofBehaviour.{u} b).runFrom (n + 1) PUnit.unit k = b (n + (k + 1))
    rw [runFrom_ofBehaviour]
    congr 1
    omega

theorem behaviour_ofBehaviour (b : Nat → O) : (ofBehaviour.{u} b).behaviour = b := by
  funext n
  exact (runFrom_ofBehaviour.{u} b n 0).trans (congrArg b (Nat.zero_add _))

end PhasedAutoMachine

structure PhasedAutoMooreMachine (O : Type) : Type (u + 1) where
  State : Nat → Type u
  initial : State 0
  step : (n : Nat) → State n → State (n + 1)
  observe : (n : Nat) → State n → O

namespace PhasedAutoMooreMachine

variable {O : Type}

@[expose] def runFrom (m : PhasedAutoMooreMachine.{u} O) (n : Nat) (s : m.State n) : Nat → O
  | 0 => m.observe n s
  | k + 1 => m.runFrom (n + 1) (m.step n s) k

@[expose] def behaviour (m : PhasedAutoMooreMachine.{u} O) (n : Nat) : O :=
  m.runFrom 0 m.initial n

@[expose] def ofBehaviour (b : Nat → O) : PhasedAutoMooreMachine.{u} O :=
  ⟨fun _ => PUnit.{u + 1}, PUnit.unit, fun _ _ => PUnit.unit, fun n _ => b n⟩

theorem runFrom_ofBehaviour (b : Nat → O) :
    ∀ (k n : Nat), (ofBehaviour.{u} b).runFrom n PUnit.unit k = b (n + k)
  | 0, n => by simp [runFrom, ofBehaviour]
  | k + 1, n => by
    change (ofBehaviour.{u} b).runFrom (n + 1) PUnit.unit k = b (n + (k + 1))
    rw [runFrom_ofBehaviour]
    congr 1
    omega

theorem behaviour_ofBehaviour (b : Nat → O) : (ofBehaviour.{u} b).behaviour = b := by
  funext n
  exact (runFrom_ofBehaviour.{u} b n 0).trans (congrArg b (Nat.zero_add _))

end PhasedAutoMooreMachine

inductive BehaviourShape : Type 1 where
  | mealy (I O : Type)
  | moore (I O : Type)
  | autonomous (O : Type)

namespace BehaviourShape

@[expose, reducible] def Obs : BehaviourShape → Type
  | .mealy I O => List I → I → O
  | .moore I O => List I → O
  | .autonomous O => Nat → O

@[expose, reducible] def hasInput : BehaviourShape → Bool
  | .mealy _ _ => true
  | .moore _ _ => true
  | .autonomous _ => false

@[expose] def ConstantAction : (s : BehaviourShape) → s.Obs → Prop
  | .mealy _ O, b => ∃ o : O, ∀ h i, b h i = o
  | .moore _ O, b => ∃ o : O, ∀ h, b h = o
  | .autonomous O, b => ∃ o : O, ∀ n, b n = o

@[expose] def FixedInAdvance : (s : BehaviourShape) → s.Obs → Prop
  | .mealy _ O, b => ∃ f : Nat → O, ∀ h i, b h i = f h.length
  | .moore _ O, b => ∃ f : Nat → O, ∀ h, b h = f h.length
  | .autonomous _, _ => True

theorem ConstantAction.fixedInAdvance {s : BehaviourShape} {b : s.Obs} (h : s.ConstantAction b) :
    s.FixedInAdvance b := by
  cases s with
  | mealy _ _ => obtain ⟨o, ho⟩ := h; exact ⟨fun _ => o, ho⟩
  | moore _ _ => obtain ⟨o, ho⟩ := h; exact ⟨fun _ => o, ho⟩
  | autonomous _ => trivial

inductive Covered : BehaviourShape → Type 1 where
  | mealy {I O : Type} (inCode : HasCode I) (outCode : HasCode O) : Covered (.mealy I O)
  | moore {I O : Type} (inCode : HasCode I) (outCode : HasCode O) : Covered (.moore I O)
  | autonomous {O : Type} (outCode : HasCode O) : Covered (.autonomous O)

@[expose, reducible] def Covered.toCovered : {s : BehaviourShape} → Covered s → LeanIntent.Covered s.Obs
  | .mealy I O, .mealy hi ho => by
    letI := hi; letI := ho
    exact inferInstanceAs (LeanIntent.Covered (List I → I → O))
  | .moore I O, .moore hi ho => by
    letI := hi; letI := ho
    exact inferInstanceAs (LeanIntent.Covered (List I → O))
  | .autonomous O, .autonomous ho => by
    letI := ho
    exact inferInstanceAs (LeanIntent.Covered (Nat → O))

theorem Covered.constant_apply : {s : BehaviourShape} → (sc : Covered s) → {b : s.Obs} →
    @Witness.Constant s.Obs sc.toCovered b → s.ConstantAction b
  | .mealy _ _, .mealy _ ho, _, ⟨v, rfl⟩ =>
    ⟨ho.iso.inv ((Sig.flat ho.code).inv (Sig.Fn.const _ v _)), fun _ _ => rfl⟩
  | .moore _ _, .moore _ ho, _, ⟨v, rfl⟩ =>
    ⟨ho.iso.inv ((Sig.flat ho.code).inv (Sig.Fn.const _ v _)), fun _ => rfl⟩
  | .autonomous _, .autonomous ho, _, ⟨v, rfl⟩ =>
    ⟨ho.iso.inv ((Sig.flat ho.code).inv (Sig.Fn.const _ v _)), fun _ => rfl⟩

end BehaviourShape

inductive Behaviour.Stands : (W : Type w) → (s : BehaviourShape) → (W → s.Obs) → Prop
  | private decl {W : Type w} (s : BehaviourShape) (obs : W → s.Obs) :
      Behaviour.Stands W s obs

class CoveredBehaviour (W : Type w) where
  shape : BehaviourShape
  shapeCovered : shape.Covered
  obs : W → shape.Obs
  stands : Behaviour.Stands W shape obs

theorem HigherMachine.stands (I O : Type) :
    Behaviour.Stands (HigherMachine.{u} I O) (.mealy I O) HigherMachine.behaviour :=
  Behaviour.Stands.decl (.mealy I O) HigherMachine.behaviour

theorem MooreMachine.stands (I O : Type) :
    Behaviour.Stands (MooreMachine.{u} I O) (.moore I O) MooreMachine.behaviour :=
  Behaviour.Stands.decl (.moore I O) MooreMachine.behaviour

theorem AutoMachine.stands (O : Type) :
    Behaviour.Stands (AutoMachine.{u} O) (.autonomous O) AutoMachine.behaviour :=
  Behaviour.Stands.decl (.autonomous O) AutoMachine.behaviour

theorem AutoMooreMachine.stands (O : Type) :
    Behaviour.Stands (AutoMooreMachine.{u} O) (.autonomous O) AutoMooreMachine.behaviour :=
  Behaviour.Stands.decl (.autonomous O) AutoMooreMachine.behaviour

theorem PhasedMachine.stands (I O : Type) :
    Behaviour.Stands (PhasedMachine.{u} I O) (.mealy I O) PhasedMachine.behaviour :=
  Behaviour.Stands.decl (.mealy I O) PhasedMachine.behaviour

theorem PhasedMooreMachine.stands (I O : Type) :
    Behaviour.Stands (PhasedMooreMachine.{u} I O) (.moore I O) PhasedMooreMachine.behaviour :=
  Behaviour.Stands.decl (.moore I O) PhasedMooreMachine.behaviour

theorem PhasedAutoMachine.stands (O : Type) :
    Behaviour.Stands (PhasedAutoMachine.{u} O) (.autonomous O) PhasedAutoMachine.behaviour :=
  Behaviour.Stands.decl (.autonomous O) PhasedAutoMachine.behaviour

theorem PhasedAutoMooreMachine.stands (O : Type) :
    Behaviour.Stands (PhasedAutoMooreMachine.{u} O) (.autonomous O) PhasedAutoMooreMachine.behaviour :=
  Behaviour.Stands.decl (.autonomous O) PhasedAutoMooreMachine.behaviour

instance {I O : Type} [hi : HasCode I] [ho : HasCode O] :
    CoveredBehaviour (HigherMachine.{u} I O) :=
  ⟨.mealy I O, .mealy hi ho, HigherMachine.behaviour, HigherMachine.stands I O⟩

instance {I O : Type} [hi : HasCode I] [ho : HasCode O] :
    CoveredBehaviour (MooreMachine.{u} I O) :=
  ⟨.moore I O, .moore hi ho, MooreMachine.behaviour, MooreMachine.stands I O⟩

instance {O : Type} [ho : HasCode O] :
    CoveredBehaviour (AutoMachine.{u} O) :=
  ⟨.autonomous O, .autonomous ho, AutoMachine.behaviour, AutoMachine.stands O⟩

instance {O : Type} [ho : HasCode O] :
    CoveredBehaviour (AutoMooreMachine.{u} O) :=
  ⟨.autonomous O, .autonomous ho, AutoMooreMachine.behaviour, AutoMooreMachine.stands O⟩

instance {I O : Type} [hi : HasCode I] [ho : HasCode O] :
    CoveredBehaviour (PhasedMachine.{u} I O) :=
  ⟨.mealy I O, .mealy hi ho, PhasedMachine.behaviour, PhasedMachine.stands I O⟩

instance {I O : Type} [hi : HasCode I] [ho : HasCode O] :
    CoveredBehaviour (PhasedMooreMachine.{u} I O) :=
  ⟨.moore I O, .moore hi ho, PhasedMooreMachine.behaviour, PhasedMooreMachine.stands I O⟩

instance {O : Type} [ho : HasCode O] :
    CoveredBehaviour (PhasedAutoMachine.{u} O) :=
  ⟨.autonomous O, .autonomous ho, PhasedAutoMachine.behaviour, PhasedAutoMachine.stands O⟩

instance {O : Type} [ho : HasCode O] :
    CoveredBehaviour (PhasedAutoMooreMachine.{u} O) :=
  ⟨.autonomous O, .autonomous ho, PhasedAutoMooreMachine.behaviour, PhasedAutoMooreMachine.stands O⟩

namespace CoveredBehaviour

@[expose, reducible] def Obs (W : Type w) [cb : CoveredBehaviour W] : Type := cb.shape.Obs

instance obsCovered (W : Type w) [cb : CoveredBehaviour W] : Covered (Obs W) :=
  cb.shapeCovered.toCovered

abbrev sig (W : Type w) [CoveredBehaviour W] : Sig := (obsCovered W).sig

variable {W : Type w} [cb : CoveredBehaviour W]

@[expose] def readingOf (w : W) : Obs W := cb.obs w

theorem constant_apply {b : Obs W} (h : Witness.Constant b) : cb.shape.ConstantAction b :=
  cb.shapeCovered.constant_apply h

end CoveredBehaviour

open CoveredBehaviour

@[expose] def behaviourDegenerate (W : Type w) [CoveredBehaviour W] : List (Degenerate (CoveredBehaviour.sig W)) :=
  degenerate (Obs W)

section BehaviourVerdicts

variable {W : Type w} [cb : CoveredBehaviour W]

@[expose] def Degenerate.IsBehaviour (d : Degenerate (CoveredBehaviour.sig W)) (w : W) : Prop :=
  d.Is (readingOf w)

@[expose] def Degenerate.MeetsBehaviour (d : Degenerate (CoveredBehaviour.sig W))
    (r : IntentRecord W) : Prop :=
  ∃ w, d.IsBehaviour w ∧ r.Meets w

theorem Degenerate.isBehaviour_congr (d : Degenerate (CoveredBehaviour.sig W)) {w w' : W}
    (h : readingOf w = readingOf w') : d.IsBehaviour w ↔ d.IsBehaviour w' := by
  rw [Degenerate.IsBehaviour, Degenerate.IsBehaviour, h]

@[expose] def behaviourVerdicts (r : IntentRecord W) (bs : List Bool) : List Prop :=
  truthGoals (fun d : Degenerate (CoveredBehaviour.sig W) => d.MeetsBehaviour r)
    (behaviourDegenerate W) bs

@[expose] def BehaviourVerdicts (r : IntentRecord W) (bs : List Bool) : Prop :=
  Goals (behaviourVerdicts r bs)

@[expose] def intendedBehaviourVerdicts (r : IntentRecord W) (bs : List Bool) : Prop :=
  bs.length = (behaviourDegenerate W).length ∧
    ∀ (i : Nat) (hb : i < bs.length) (hd : i < (behaviourDegenerate W).length),
      (bs[i] = true ↔ ∃ w, (behaviourDegenerate W)[i].Is (readingOf w) ∧
        (∀ x ∈ r.dom, x.holds w) ∧ ∀ p ∈ r.props, p.holds w)

theorem behaviourVerdicts_correct (r : IntentRecord W) (bs : List Bool) :
    BehaviourVerdicts r bs ↔ intendedBehaviourVerdicts r bs := by
  rw [BehaviourVerdicts, behaviourVerdicts, goals_truthGoals]
  simp only [intendedBehaviourVerdicts, Degenerate.MeetsBehaviour, Degenerate.IsBehaviour,
    IntentRecord.Meets, IntentRecord.Dom, IntentRecord.Props]

@[expose] def behaviourMetBy (W : Type w) [CoveredBehaviour W] (bs : List Bool) :
    List (Degenerate (CoveredBehaviour.sig W)) :=
  truthsTrue (behaviourDegenerate W) bs

theorem mem_behaviourMetBy {r : IntentRecord W} {bs : List Bool} (h : BehaviourVerdicts r bs)
    (d : Degenerate (CoveredBehaviour.sig W)) :
    d ∈ behaviourMetBy W bs ↔ d ∈ behaviourDegenerate W ∧ d.MeetsBehaviour r :=
  mem_truthsTrue _ d _ bs h

theorem behaviourMetBy_eq_nil_iff {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) :
    behaviourMetBy W bs = [] ↔ ∀ d ∈ behaviourDegenerate W, ¬ d.MeetsBehaviour r := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun d => by rw [mem_behaviourMetBy h]; exact not_and

theorem not_meets_of_behaviourMetBy_eq_nil {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) (he : behaviourMetBy W bs = [])
    {d : Degenerate (CoveredBehaviour.sig W)} (hd : d ∈ behaviourDegenerate W) {w : W}
    (hw : d.IsBehaviour w) : ¬ r.Meets w :=
  fun hm => (behaviourMetBy_eq_nil_iff h).mp he d hd ⟨w, hw, hm⟩

@[expose] def Degenerate.behaviourLabel {σ : Sig} : Degenerate σ → String
  | .const _ => "the record allows a subject whose observable behaviour gives one output whatever its inputs"
  | .proj _ => "the record allows a subject whose observable behaviour gives as its output what it was \
      given, what a function among its inputs returns, or a part of either"
  | .others => "the record allows a subject whose observable behaviour gives one output whatever its \
      inputs, at some output other than the empty one"

@[expose] def Degenerate.behaviourNameAt {σ : Sig} (i : Nat) (d : Degenerate σ) : String :=
  String.ofList
    ('#' :: ((Codec.nat 0 ':' (by decide)).print (i + 1) ++ (' ' :: d.behaviourLabel.toList)))

theorem Degenerate.behaviourNameAt_inj {σ : Sig} {i j : Nat} {d₁ d₂ : Degenerate σ}
    (h : d₁.behaviourNameAt i = d₂.behaviourNameAt j) : i = j := by
  have hl := congrArg String.toList h
  simp only [behaviourNameAt, String.toList_ofList, List.cons.injEq, true_and] at hl
  have hp := congrArg (Codec.nat 0 ':' (by decide)).parse hl
  rw [(Codec.nat 0 ':' (by decide)).parse_print, (Codec.nat 0 ':' (by decide)).parse_print] at hp
  exact Nat.succ.inj (congrArg Prod.fst (Option.some.inj hp))

@[expose] def behaviourConsequence (W : Type w) [CoveredBehaviour W]
    (i : Fin (behaviourDegenerate W).length) : Consequence W :=
  ⟨(behaviourDegenerate W)[i].behaviourNameAt i.val, .possibility,
    (behaviourDegenerate W)[i].IsBehaviour⟩

theorem behaviourConsequence_name_inj {i j : Fin (behaviourDegenerate W).length}
    (h : (behaviourConsequence W i).name = (behaviourConsequence W j).name) : i = j :=
  Fin.ext (Degenerate.behaviourNameAt_inj h)

theorem behaviourConsequence_eq_of_name_eq {i j : Fin (behaviourDegenerate W).length}
    (h : (behaviourConsequence W i).name = (behaviourConsequence W j).name) :
    behaviourConsequence W i = behaviourConsequence W j :=
  congrArg (behaviourConsequence W) (behaviourConsequence_name_inj h)

theorem behaviourDeclined_keptBy_iff (i : Fin (behaviourDegenerate W).length) (r : IntentRecord W) :
    (Answer.mk (behaviourConsequence W i) .declined).KeptBy r ↔
      ¬ (behaviourDegenerate W)[i].MeetsBehaviour r := by
  simp only [Answer.KeptBy, behaviourConsequence, Degenerate.MeetsBehaviour]
  exact ⟨fun h ⟨w, hi, hm⟩ => h w hm hi, fun h w hm hi => h ⟨w, hi, hm⟩⟩

@[expose] def behaviourPossibilities {r : IntentRecord W} {bs : List Bool}
    (_ : BehaviourVerdicts r bs) : List (Consequence W) :=
  (truthsTrue (List.finRange (behaviourDegenerate W).length) bs).map (behaviourConsequence W)

theorem mem_behaviourPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) (x : Consequence W) :
    x ∈ behaviourPossibilities h ↔
      ∃ i : Fin (behaviourDegenerate W).length,
        (behaviourDegenerate W)[i].MeetsBehaviour r ∧ x = behaviourConsequence W i := by
  have hg : Goals (truthGoals (fun i : Fin (behaviourDegenerate W).length =>
      (behaviourDegenerate W)[i].MeetsBehaviour r)
      (List.finRange (behaviourDegenerate W).length) bs) := by
    rw [goals_truthGoals]
    have hm := (goals_truthGoals (fun d : Degenerate (CoveredBehaviour.sig W) =>
      d.MeetsBehaviour r) (behaviourDegenerate W) bs).mp h
    refine ⟨by simpa using hm.1, fun k hb hk => ?_⟩
    have hk' : k < (behaviourDegenerate W).length := by simpa using hk
    simpa [List.getElem_finRange] using hm.2 k hb hk'
  simp only [behaviourPossibilities, List.mem_map, mem_truthsTrue _ _ _ bs hg, List.mem_finRange,
    true_and]
  exact ⟨fun ⟨i, hm, e⟩ => ⟨i, hm, e.symm⟩, fun ⟨i, hm, e⟩ => ⟨i, hm, e.symm⟩⟩

theorem behaviourPossibilities_holdsOf {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) (x : Consequence W) (hx : x ∈ behaviourPossibilities h) :
    x.kind = .possibility ∧ x.HoldsOf r := by
  obtain ⟨i, ⟨w, hi, hm⟩, rfl⟩ := (mem_behaviourPossibilities h x).mp hx
  exact ⟨rfl, w, hm, hi⟩

theorem map_holds_behaviourPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) :
    (behaviourPossibilities h).map Consequence.holds =
      (behaviourMetBy W bs).map Degenerate.IsBehaviour := by
  simp only [behaviourPossibilities, behaviourMetBy, List.map_map]
  have e : Consequence.holds ∘ behaviourConsequence W =
      Degenerate.IsBehaviour ∘
        fun i : Fin (behaviourDegenerate W).length => (behaviourDegenerate W)[i] := rfl
  rw [e, ← List.map_map, map_getElem_truthsTrue_finRange]

theorem behaviourPossibilities_names_nodup {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) :
    ((behaviourPossibilities h).map Consequence.name).Nodup := by
  simp only [behaviourPossibilities, List.map_map]
  exact List.Pairwise.map (Consequence.name ∘ behaviourConsequence W)
    (fun _ _ hne heq => hne (behaviourConsequence_name_inj heq))
    (List.Pairwise.sublist (truthsTrue_sublist _ bs) (List.nodup_finRange _))

theorem find?_behaviourPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) {x : Consequence W} (hx : x ∈ behaviourPossibilities h) :
    (behaviourPossibilities h).find? (·.name == x.name) = some x :=
  find?_eq_some_of_nodup_map (behaviourPossibilities_names_nodup h) hx

theorem find?_map_behaviourPossibilities {α : Type _} {r : IntentRecord W} {bs : List Bool}
    (h : BehaviourVerdicts r bs) (f : Consequence W → α) (name : α → String)
    (hn : ∀ c, name (f c) = c.name) {x : Consequence W} (hx : x ∈ behaviourPossibilities h) :
    ((behaviourPossibilities h).map f).find? (fun a => name a == x.name) = some (f x) := by
  have hnd : (((behaviourPossibilities h).map f).map name).Nodup := by
    rw [List.map_map]
    have e : name ∘ f = Consequence.name := funext hn
    rw [e]
    exact behaviourPossibilities_names_nodup h
  have hx' : f x ∈ (behaviourPossibilities h).map f := List.mem_map.mpr ⟨x, hx, rfl⟩
  simpa [hn] using find?_eq_some_of_nodup_map hnd hx'

end BehaviourVerdicts

inductive BehaviourWitness (σ : Sig) where
  | obs (t : Witness σ)
  | constantAction
  | fixedInAdvance

@[expose] def behaviourWitnesses (W : Type w) [cb : CoveredBehaviour W] :
    List (BehaviourWitness (CoveredBehaviour.sig W)) :=
  (witnesses (Obs W)).map .obs ++
    (if cb.shape.hasInput then [.constantAction, .fixedInAdvance] else [.constantAction])

private theorem admitted_strategy_iff {W : Type w} {q : Pair W} {P : W → Prop} :
    (∀ x, q.pre x → ∃ w, P w ∧ q.post x w) ↔
      ∃ s : (x : q.Input) → q.pre x → W, ∀ x hx, P (s x hx) ∧ q.post x (s x hx) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun p : { x : q.Input // q.pre x } => h p.1 p.2)
    exact ⟨fun x hx => f ⟨x, hx⟩, fun x hx => hf ⟨x, hx⟩⟩
  · rintro ⟨s, hs⟩ x hx
    exact ⟨s x hx, hs x hx⟩

section BehaviourWitnesses

variable {W : Type w} [cb : CoveredBehaviour W]

@[expose] def BehaviourWitness.Admits : BehaviourWitness (CoveredBehaviour.sig W) → W → Prop
  | .obs .vacuous, _ => True
  | .obs .table, w => Witness.Constant (readingOf w)
  | .obs (.blind i), w => Witness.BlindTo i.val (readingOf w)
  | .obs (.fixed d), w => d.IsBehaviour w
  | .obs (.timed k), w => Witness.TimedBy k (readingOf w)
  | .constantAction, w => cb.shape.ConstantAction (readingOf w)
  | .fixedInAdvance, w => cb.shape.FixedInAdvance (readingOf w)

@[expose] def BehaviourWitness.Meets (t : BehaviourWitness (CoveredBehaviour.sig W))
    (q : Pair W) : Prop :=
  match t with
  | .obs .vacuous => ∀ w, q.Met w
  | .obs (.fixed d) => ∃ w, d.IsBehaviour w ∧ q.Met w
  | t => ∀ x, q.pre x → ∃ w, t.Admits w ∧ q.post x w

theorem BehaviourWitness.admits_congr (t : BehaviourWitness (CoveredBehaviour.sig W)) {w w' : W}
    (h : readingOf w = readingOf w') : t.Admits w ↔ t.Admits w' := by
  match t with
  | .obs .vacuous => exact Iff.rfl
  | .obs .table => simp only [BehaviourWitness.Admits, h]
  | .obs (.blind _) => simp only [BehaviourWitness.Admits, h]
  | .obs (.fixed d) => exact d.isBehaviour_congr h
  | .obs (.timed _) => simp only [BehaviourWitness.Admits, h]
  | .constantAction => simp only [BehaviourWitness.Admits, h]
  | .fixedInAdvance => simp only [BehaviourWitness.Admits, h]

theorem BehaviourWitness.vacuous_meets_iff (q : Pair W) :
    (BehaviourWitness.obs .vacuous : BehaviourWitness (CoveredBehaviour.sig W)).Meets q ↔
      ∀ s : (x : q.Input) → q.pre x → W, ∀ x hx, q.post x (s x hx) :=
  ⟨fun h s x hx => h (s x hx) x hx, fun h w x hx => h (fun _ _ => w) x hx⟩

theorem BehaviourWitness.fixed_meets_iff (q : Pair W) (d : Degenerate (CoveredBehaviour.sig W)) :
    (BehaviourWitness.obs (.fixed d)).Meets q ↔
      ∃ w, d.IsBehaviour w ∧ ∀ x, q.pre x → q.post x w :=
  Iff.rfl

theorem BehaviourWitness.meets_iff_strategy (q : Pair W)
    (t : BehaviourWitness (CoveredBehaviour.sig W))
    (hv : t ≠ .obs .vacuous) (hf : ∀ d, t ≠ .obs (.fixed d)) :
    t.Meets q ↔ ∃ s : (x : q.Input) → q.pre x → W,
      ∀ x hx, t.Admits (s x hx) ∧ q.post x (s x hx) := by
  have hm : t.Meets q ↔ ∀ x, q.pre x → ∃ w, t.Admits w ∧ q.post x w := by
    match t with
    | .obs .vacuous => exact absurd rfl hv
    | .obs (.fixed d) => exact absurd rfl (hf d)
    | .obs .table | .obs (.blind _) | .obs (.timed _) | .constantAction
    | .fixedInAdvance => exact Iff.rfl
  rw [hm]
  exact admitted_strategy_iff

theorem BehaviourWitness.constantAction_meets_of_met {q : Pair W} {w : W}
    (hw : cb.shape.ConstantAction (readingOf w)) (h : q.Met w) :
    (BehaviourWitness.constantAction : BehaviourWitness (CoveredBehaviour.sig W)).Meets q :=
  fun x hx => ⟨w, hw, h x hx⟩

theorem BehaviourWitness.constantAction_meets_of_table {q : Pair W}
    (h : (BehaviourWitness.obs .table : BehaviourWitness (CoveredBehaviour.sig W)).Meets q) :
    (BehaviourWitness.constantAction : BehaviourWitness (CoveredBehaviour.sig W)).Meets q :=
  fun x hx =>
    let ⟨w, hw, hp⟩ := h x hx
    ⟨w, CoveredBehaviour.constant_apply hw, hp⟩

theorem BehaviourWitness.fixedInAdvance_meets_of_constantAction {q : Pair W}
    (h : (BehaviourWitness.constantAction : BehaviourWitness (CoveredBehaviour.sig W)).Meets q) :
    (BehaviourWitness.fixedInAdvance : BehaviourWitness (CoveredBehaviour.sig W)).Meets q :=
  fun x hx =>
    let ⟨w, hw, hp⟩ := h x hx
    ⟨w, hw.fixedInAdvance, hp⟩

theorem BehaviourWitness.fixedInAdvance_meets_of_met {q : Pair W} {w : W}
    (hw : cb.shape.FixedInAdvance (readingOf w)) (h : q.Met w) :
    (BehaviourWitness.fixedInAdvance : BehaviourWitness (CoveredBehaviour.sig W)).Meets q :=
  fun x hx => ⟨w, hw, h x hx⟩

theorem BehaviourWitness.not_meets_of_unserved {q : Pair W} {x : q.Input} (hx : q.pre x)
    (h : ∀ w, ¬ q.post x w) (t : BehaviourWitness (CoveredBehaviour.sig W))
    (hv : t ≠ .obs .vacuous) : ¬ t.Meets q := by
  match t with
  | .obs .vacuous => exact absurd rfl hv
  | .obs (.fixed _) => exact fun ⟨w, _, hm⟩ => h w (hm x hx)
  | .obs .table | .obs (.blind _) | .obs (.timed _) | .constantAction | .fixedInAdvance =>
    exact fun hm => let ⟨w, _, hp⟩ := hm x hx; h w hp

theorem BehaviourWitness.vacuous_not_meets_of_unserved {q : Pair W} {x : q.Input} (hx : q.pre x)
    (hw : Nonempty W) (h : ∀ w, ¬ q.post x w) :
    ¬ (BehaviourWitness.obs .vacuous : BehaviourWitness (CoveredBehaviour.sig W)).Meets q := by
  obtain ⟨w₀⟩ := hw
  exact fun hm => h w₀ (hm w₀ x hx)

theorem mem_behaviourWitnesses_iff (t : BehaviourWitness (CoveredBehaviour.sig W)) :
    t ∈ behaviourWitnesses W ↔
      t = .obs .vacuous ∨ t = .obs .table ∨
        (2 ≤ (CoveredBehaviour.sig W).args.length ∧ ∃ i, t = .obs (.blind i)) ∨
        (∃ d, d ∈ (CoveredBehaviour.sig W).degenerate ∧ t = .obs (.fixed d)) ∨
        (∃ k, ((∃ xs ys, xs ≠ ys ∧ k.read xs = k.read ys) ∨ k.InClock) ∧
          t = .obs (.timed k)) ∨
        t = .constantAction ∨ (cb.shape.hasInput = true ∧ t = .fixedInAdvance) := by
  unfold behaviourWitnesses
  cases hi : cb.shape.hasInput
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, false_and]
    constructor
    · rintro (⟨t', ht', rfl⟩ | h)
      · rcases (Sig.mem_witnesses_iff t').mp ht' with
          rfl | rfl | ⟨hn, i, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl ⟨hn, i, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
    · have hw := fun t' => (Sig.mem_witnesses_iff (σ := CoveredBehaviour.sig W) t').mpr
      rintro (rfl | rfl | ⟨hn, i, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩ | h)
      · exact .inl ⟨_, hw _ (.inl rfl), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inl rfl)), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inl ⟨hn, i, rfl⟩))), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inr (.inr ⟨k, hk, rfl⟩)))), rfl⟩
      · exact .inr h
  · simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false, true_and]
    constructor
    · rintro (⟨t', ht', rfl⟩ | h | h)
      · rcases (Sig.mem_witnesses_iff t').mp ht' with
          rfl | rfl | ⟨hn, i, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl ⟨hn, i, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
    · have hw := fun t' => (Sig.mem_witnesses_iff (σ := CoveredBehaviour.sig W) t').mpr
      rintro (rfl | rfl | ⟨hn, i, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩ | h | h)
      · exact .inl ⟨_, hw _ (.inl rfl), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inl rfl)), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inl ⟨hn, i, rfl⟩))), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))), rfl⟩
      · exact .inl ⟨_, hw _ (.inr (.inr (.inr (.inr ⟨k, hk, rfl⟩)))), rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem length_behaviourWitnesses (W : Type w) [cb : CoveredBehaviour W] :
    (behaviourWitnesses W).length =
      (witnesses (Obs W)).length + if cb.shape.hasInput then 2 else 1 := by
  unfold behaviourWitnesses
  cases cb.shape.hasInput <;> simp

theorem BehaviourWitness.vacuous_mem :
    (BehaviourWitness.obs .vacuous : BehaviourWitness (CoveredBehaviour.sig W)) ∈
      behaviourWitnesses W :=
  (mem_behaviourWitnesses_iff _).mpr (.inl rfl)

theorem BehaviourWitness.constantAction_mem :
    (BehaviourWitness.constantAction : BehaviourWitness (CoveredBehaviour.sig W)) ∈
      behaviourWitnesses W :=
  (mem_behaviourWitnesses_iff _).mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))

theorem BehaviourWitness.fixedInAdvance_mem (h : cb.shape.hasInput = true) :
    (BehaviourWitness.fixedInAdvance : BehaviourWitness (CoveredBehaviour.sig W)) ∈
      behaviourWitnesses W :=
  (mem_behaviourWitnesses_iff _).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, rfl⟩))))))

theorem behaviourWitnesses_ne_nil (W : Type w) [CoveredBehaviour W] :
    behaviourWitnesses W ≠ [] :=
  List.ne_nil_of_mem BehaviourWitness.vacuous_mem

@[expose] def Pair.BehaviourMetTrivially (q : Pair W) : Prop :=
  (∀ s : (x : q.Input) → q.pre x → W, ∀ x hx, q.post x (s x hx)) ∨
    (∃ s : (x : q.Input) → q.pre x → W,
      ∀ x hx, Witness.Constant (readingOf (s x hx)) ∧ q.post x (s x hx)) ∨
    (2 ≤ (CoveredBehaviour.sig W).args.length ∧
      ∃ i < (CoveredBehaviour.sig W).args.length, ∃ s : (x : q.Input) → q.pre x → W,
        ∀ x hx, Witness.BlindTo i (readingOf (s x hx)) ∧ q.post x (s x hx)) ∨
    (∃ d ∈ degenerate (Obs W), ∃ w, d.Is (readingOf w) ∧ ∀ x, q.pre x → q.post x w) ∨
    (∃ k : ArgClock (CoveredBehaviour.sig W).args,
      ((∃ xs ys, xs ≠ ys ∧ k.read xs = k.read ys) ∨ k.InClock) ∧
      ∃ s : (x : q.Input) → q.pre x → W,
        ∀ x hx, Witness.TimedBy k (readingOf (s x hx)) ∧ q.post x (s x hx)) ∨
    (∃ s : (x : q.Input) → q.pre x → W,
      ∀ x hx, cb.shape.ConstantAction (readingOf (s x hx)) ∧ q.post x (s x hx)) ∨
    (cb.shape.hasInput = true ∧ ∃ s : (x : q.Input) → q.pre x → W,
      ∀ x hx, cb.shape.FixedInAdvance (readingOf (s x hx)) ∧ q.post x (s x hx))

theorem behaviourMetTrivially_iff (q : Pair W) :
    q.BehaviourMetTrivially ↔ ∃ t ∈ behaviourWitnesses W, t.Meets q := by
  have st := fun (t : BehaviourWitness (CoveredBehaviour.sig W)) (hv : t ≠ .obs .vacuous)
    (hf : ∀ d, t ≠ .obs (.fixed d)) => BehaviourWitness.meets_iff_strategy q t hv hf
  have mem := fun t => (mem_behaviourWitnesses_iff (W := W) t).mpr
  constructor
  · rintro (h | h | ⟨hn, i, hi, h⟩ | ⟨d, hd, h⟩ | ⟨k, hk, h⟩ | h | ⟨hi, h⟩)
    · exact ⟨_, mem _ (.inl rfl), (BehaviourWitness.vacuous_meets_iff q).mpr h⟩
    · exact ⟨_, mem _ (.inr (.inl rfl)), (st (.obs .table) nofun nofun).mpr h⟩
    · exact ⟨_, mem _ (.inr (.inr (.inl ⟨hn, ⟨i, hi⟩, rfl⟩))),
        (st (.obs (.blind ⟨i, hi⟩)) nofun nofun).mpr h⟩
    · exact ⟨_, mem _ (.inr (.inr (.inr (.inl ⟨d, hd, rfl⟩)))), h⟩
    · exact ⟨_, mem _ (.inr (.inr (.inr (.inr (.inl ⟨k, hk, rfl⟩))))),
        (st (.obs (.timed k)) nofun nofun).mpr h⟩
    · exact ⟨_, BehaviourWitness.constantAction_mem, (st .constantAction nofun nofun).mpr h⟩
    · exact ⟨_, BehaviourWitness.fixedInAdvance_mem hi, (st .fixedInAdvance nofun nofun).mpr h⟩
  · rintro ⟨t, ht, hm⟩
    rcases (mem_behaviourWitnesses_iff t).mp ht with
      rfl | rfl | ⟨hn, i, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | ⟨hi, rfl⟩
    · exact .inl ((BehaviourWitness.vacuous_meets_iff q).mp hm)
    · exact .inr (.inl ((st (.obs .table) nofun nofun).mp hm))
    · exact .inr (.inr (.inl ⟨hn, i.val, i.isLt, (st (.obs (.blind i)) nofun nofun).mp hm⟩))
    · exact .inr (.inr (.inr (.inl ⟨d, hd, hm⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨k, hk, (st (.obs (.timed k)) nofun nofun).mp hm⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ((st .constantAction nofun nofun).mp hm))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hi, (st .fixedInAdvance nofun nofun).mp hm⟩)))))

@[expose] def behaviourWitnessVerdicts (q : Pair W) (bs : List Bool) : List Prop :=
  if (CoveredBehaviour.sig W).strayClock then [False]
  else truthGoals (fun t : BehaviourWitness (CoveredBehaviour.sig W) => t.Meets q)
    (behaviourWitnesses W) bs

@[expose] def BehaviourWitnessVerdicts (q : Pair W) (bs : List Bool) : Prop :=
  Goals (behaviourWitnessVerdicts q bs)

@[expose] def intendedBehaviourWitnessVerdicts (q : Pair W) (bs : List Bool) : Prop :=
  (CoveredBehaviour.sig W).strayClock = false ∧ bs.length = (behaviourWitnesses W).length ∧
    ∀ (i : Nat) (hb : i < bs.length) (hd : i < (behaviourWitnesses W).length),
      (bs[i] = true ↔ (behaviourWitnesses W)[i].Meets q)

theorem behaviourWitnessVerdicts_correct (q : Pair W) (bs : List Bool) :
    BehaviourWitnessVerdicts q bs ↔ intendedBehaviourWitnessVerdicts q bs := by
  rw [BehaviourWitnessVerdicts, behaviourWitnessVerdicts, intendedBehaviourWitnessVerdicts]
  cases h : (CoveredBehaviour.sig W).strayClock
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    exact goals_truthGoals _ _ bs
  · simp [Goals]

theorem not_behaviourWitnessVerdicts_of_strayClock (h : (CoveredBehaviour.sig W).strayClock = true)
    (q : Pair W) (bs : List Bool) : ¬ BehaviourWitnessVerdicts q bs := by
  rw [behaviourWitnessVerdicts_correct]
  rintro ⟨hs, _⟩
  rw [h] at hs
  exact Bool.noConfusion hs

theorem behaviourTimed_mem_of_namedClock {q : Pair W} {bs : List Bool}
    (h : BehaviourWitnessVerdicts q bs)
    (i : Nat) (hi : i < (CoveredBehaviour.sig W).args.length)
    (o : Ty.NamedClock (CoveredBehaviour.sig W).args[i]) :
    ∃ (p : Σ p, Place.Path (.code (CoveredBehaviour.sig W).args[i]) p)
      (r : Place.ArgPath p.1 (CoveredBehaviour.sig W).args),
      o.path? = some p ∧ r.From p.2 i ∧ ArgClock.InClock ⟨p.1, r, .value⟩ ∧
        BehaviourWitness.obs (.timed ⟨p.1, r, .value⟩) ∈ behaviourWitnesses W := by
  obtain ⟨p, r, hp, hr, hk⟩ :=
    Sig.read_of_strayClock_eq_false ((behaviourWitnessVerdicts_correct q bs).mp h).1 i hi o
  exact ⟨p, r, hp, hr, hk,
    (mem_behaviourWitnesses_iff _).mpr (.inr (.inr (.inr (.inr (.inl ⟨_, .inr hk, rfl⟩)))))⟩

theorem goals_of_behaviourWitnessVerdicts {q : Pair W} {bs : List Bool}
    (h : BehaviourWitnessVerdicts q bs) :
    Goals (truthGoals (fun t : BehaviourWitness (CoveredBehaviour.sig W) => t.Meets q)
      (behaviourWitnesses W) bs) := by
  unfold BehaviourWitnessVerdicts behaviourWitnessVerdicts at h
  split at h
  · exact absurd h.1 id
  · exact h

@[expose] def behaviourReported (W : Type w) [CoveredBehaviour W] (bs : List Bool) :
    List (BehaviourWitness (CoveredBehaviour.sig W)) :=
  truthsTrue (behaviourWitnesses W) bs

theorem mem_behaviourReported {q : Pair W} {bs : List Bool} (h : BehaviourWitnessVerdicts q bs)
    (t : BehaviourWitness (CoveredBehaviour.sig W)) :
    t ∈ behaviourReported W bs ↔ t ∈ behaviourWitnesses W ∧ t.Meets q :=
  mem_truthsTrue _ t _ bs (goals_of_behaviourWitnessVerdicts h)

theorem behaviourReported_eq_nil_iff {q : Pair W} {bs : List Bool}
    (h : BehaviourWitnessVerdicts q bs) :
    behaviourReported W bs = [] ↔ ¬ q.BehaviourMetTrivially := by
  rw [List.eq_nil_iff_forall_not_mem, behaviourMetTrivially_iff]
  constructor
  · rintro hn ⟨t, ht, hm⟩
    exact hn t ((mem_behaviourReported h t).mpr ⟨ht, hm⟩)
  · intro hn t ht
    exact hn ⟨t, (mem_behaviourReported h t).mp ht⟩

end BehaviourWitnesses

end LeanIntent
