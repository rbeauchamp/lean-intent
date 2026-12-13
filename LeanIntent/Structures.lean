module

public import LeanIntent.Machines

public section

namespace LeanIntent

universe w

inductive SlotPath where
  | here
  | fst (p : SlotPath)
  | snd (p : SlotPath)
  | pfst (p : SlotPath)
  | psnd (p : SlotPath)
  deriving @[expose] DecidableEq

structure OpSlotSpec where
  slot : SlotPath
  canConst : Bool
  ignorableArgs : List Nat
  returnableArgs : List Nat
  deriving @[expose] DecidableEq

structure OpFieldSpec where
  fieldIdx : Nat
  arity : Nat
  slots : List OpSlotSpec
  deriving @[expose] DecidableEq

inductive ReachableKind where
  | opaqueMealy (memIdx initIdx stepIdx : Nat) (memFirst isPProd : Bool)
  | opaqueMoore (stateIdx initIdx stepIdx obsIdx : Nat)
  | opaqueAutoMealy (memIdx initIdx stepIdx : Nat) (memFirst isPProd : Bool)
  | opaqueAutoMoore (stateIdx initIdx stepIdx obsIdx : Nat)
  | pureTransition (stateIdx initIdx stepIdx : Nat) (hasInput : Bool)
  deriving @[expose] DecidableEq

structure StructSchema where
  ops : List OpFieldSpec
  reachable : Option ReachableKind
  deriving @[expose] DecidableEq

inductive StructCheck where
  | constOp (fieldIdx : Nat) (slot : SlotPath)
  | ignoresArg (fieldIdx : Nat) (slot : SlotPath) (argIdx : Nat)
  | returnsArg (fieldIdx : Nat) (slot : SlotPath) (argIdx : Nat)
  | reachableConst
  | reachableFixedInAdvance
  | reachableHistoryBlind
  | reachableInputBlind
  | reachableIdle
  deriving @[expose] DecidableEq

@[expose] def SlotPath.beq : SlotPath → SlotPath → Bool
  | .here, .here => true
  | .fst p, .fst q => p.beq q
  | .snd p, .snd q => p.beq q
  | .pfst p, .pfst q => p.beq q
  | .psnd p, .psnd q => p.beq q
  | _, _ => false

theorem SlotPath.beq_eq_true_iff : (p q : SlotPath) → (p.beq q = true ↔ p = q)
  | .here, .here => by simp [beq]
  | .fst p, .fst q => by simp [beq, beq_eq_true_iff p q]
  | .snd p, .snd q => by simp [beq, beq_eq_true_iff p q]
  | .pfst p, .pfst q => by simp [beq, beq_eq_true_iff p q]
  | .psnd p, .psnd q => by simp [beq, beq_eq_true_iff p q]
  | .here, .fst _ | .here, .snd _ | .here, .pfst _ | .here, .psnd _
  | .fst _, .here | .fst _, .snd _ | .fst _, .pfst _ | .fst _, .psnd _
  | .snd _, .here | .snd _, .fst _ | .snd _, .pfst _ | .snd _, .psnd _
  | .pfst _, .here | .pfst _, .fst _ | .pfst _, .snd _ | .pfst _, .psnd _
  | .psnd _, .here | .psnd _, .fst _ | .psnd _, .snd _ | .psnd _, .pfst _ => by simp [beq]

@[expose] def StructCheck.beq : StructCheck → StructCheck → Bool
  | .constOp f₁ s₁, .constOp f₂ s₂ => f₁ == f₂ && s₁.beq s₂
  | .ignoresArg f₁ s₁ a₁, .ignoresArg f₂ s₂ a₂ => f₁ == f₂ && s₁.beq s₂ && a₁ == a₂
  | .returnsArg f₁ s₁ a₁, .returnsArg f₂ s₂ a₂ => f₁ == f₂ && s₁.beq s₂ && a₁ == a₂
  | .reachableConst, .reachableConst => true
  | .reachableFixedInAdvance, .reachableFixedInAdvance => true
  | .reachableHistoryBlind, .reachableHistoryBlind => true
  | .reachableInputBlind, .reachableInputBlind => true
  | .reachableIdle, .reachableIdle => true
  | _, _ => false

theorem StructCheck.beq_eq_true_iff (c₁ c₂ : StructCheck) :
    c₁.beq c₂ = true ↔ c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp [beq, SlotPath.beq_eq_true_iff, and_assoc]

namespace OpSlotSpec

@[expose] def checks (fieldIdx : Nat) (s : OpSlotSpec) : List StructCheck :=
  (if s.canConst then [.constOp fieldIdx s.slot] else []) ++
    s.ignorableArgs.map (StructCheck.ignoresArg fieldIdx s.slot) ++
    s.returnableArgs.map (StructCheck.returnsArg fieldIdx s.slot)

theorem mem_checks_iff (fieldIdx : Nat) (s : OpSlotSpec) (c : StructCheck) :
    c ∈ s.checks fieldIdx ↔
      (s.canConst = true ∧ c = .constOp fieldIdx s.slot) ∨
      (∃ i ∈ s.ignorableArgs, c = .ignoresArg fieldIdx s.slot i) ∨
      (∃ i ∈ s.returnableArgs, c = .returnsArg fieldIdx s.slot i) := by
  unfold checks
  cases hc : s.canConst <;> simp [List.mem_append, List.mem_map, eq_comm]

end OpSlotSpec

namespace OpFieldSpec

@[expose] def checks (op : OpFieldSpec) : List StructCheck :=
  op.slots.flatMap (OpSlotSpec.checks op.fieldIdx)

theorem mem_checks_iff (op : OpFieldSpec) (c : StructCheck) :
    c ∈ op.checks ↔ ∃ s ∈ op.slots,
      (s.canConst = true ∧ c = .constOp op.fieldIdx s.slot) ∨
      (∃ i ∈ s.ignorableArgs, c = .ignoresArg op.fieldIdx s.slot i) ∨
      (∃ i ∈ s.returnableArgs, c = .returnsArg op.fieldIdx s.slot i) := by
  simp only [checks, List.mem_flatMap, OpSlotSpec.mem_checks_iff]

end OpFieldSpec

namespace ReachableKind

@[expose] def checks : ReachableKind → List StructCheck
  | .opaqueMealy .. =>
      [.reachableConst, .reachableFixedInAdvance, .reachableHistoryBlind,
       .reachableInputBlind, .reachableIdle]
  | .opaqueMoore .. =>
      [.reachableConst, .reachableFixedInAdvance, .reachableIdle]
  | .opaqueAutoMealy .. | .opaqueAutoMoore .. =>
      [.reachableConst, .reachableIdle]
  | .pureTransition _ _ _ true =>
      [.reachableFixedInAdvance, .reachableIdle]
  | .pureTransition _ _ _ false =>
      [.reachableIdle]

@[expose] def HasCheck : ReachableKind → StructCheck → Prop
  | .opaqueMealy .., c =>
      c = .reachableConst ∨ c = .reachableFixedInAdvance ∨
      c = .reachableHistoryBlind ∨ c = .reachableInputBlind ∨ c = .reachableIdle
  | .opaqueMoore .., c =>
      c = .reachableConst ∨ c = .reachableFixedInAdvance ∨ c = .reachableIdle
  | .opaqueAutoMealy .., c | .opaqueAutoMoore .., c =>
      c = .reachableConst ∨ c = .reachableIdle
  | .pureTransition _ _ _ true, c =>
      c = .reachableFixedInAdvance ∨ c = .reachableIdle
  | .pureTransition _ _ _ false, c =>
      c = .reachableIdle

theorem mem_checks_iff (rk : ReachableKind) (c : StructCheck) :
    c ∈ rk.checks ↔ rk.HasCheck c := by
  cases rk with
  | opaqueMealy _ _ _ _ _ => simp [checks, HasCheck]
  | opaqueMoore _ _ _ _ => simp [checks, HasCheck]
  | opaqueAutoMealy _ _ _ _ _ => simp [checks, HasCheck]
  | opaqueAutoMoore _ _ _ _ => simp [checks, HasCheck]
  | pureTransition _ _ _ hi => cases hi <;> simp [checks, HasCheck]

end ReachableKind

namespace StructSchema

@[expose] def checks (schema : StructSchema) : List StructCheck :=
  schema.ops.flatMap OpFieldSpec.checks ++
    match schema.reachable with
    | some rk => rk.checks
    | none => []

theorem mem_checks_iff (schema : StructSchema) (c : StructCheck) :
    c ∈ schema.checks ↔
      (∃ op ∈ schema.ops, ∃ s ∈ op.slots,
        (s.canConst = true ∧ c = .constOp op.fieldIdx s.slot) ∨
        (∃ i ∈ s.ignorableArgs, c = .ignoresArg op.fieldIdx s.slot i) ∨
        (∃ i ∈ s.returnableArgs, c = .returnsArg op.fieldIdx s.slot i)) ∨
      (∃ rk, schema.reachable = some rk ∧ rk.HasCheck c) := by
  unfold checks
  cases hr : schema.reachable with
  | none =>
    simp [List.mem_flatMap, OpFieldSpec.mem_checks_iff]
  | some rk =>
    simp [List.mem_append, List.mem_flatMap, OpFieldSpec.mem_checks_iff,
      ReachableKind.mem_checks_iff]

end StructSchema

inductive Structure.Stands : (W : Type w) → (schema : StructSchema) →
    (StructCheck → W → Prop) → Prop
  | private decl {W : Type w} (schema : StructSchema)
      (holds : StructCheck → W → Prop) : Structure.Stands W schema holds

class CoveredStructure (W : Type w) where
  schema : StructSchema
  holds : StructCheck → W → Prop
  nonempty : schema.checks ≠ []
  stands : Structure.Stands W schema holds

@[expose] def structDegenerate (W : Type w) [cs : CoveredStructure W] : List StructCheck :=
  cs.schema.checks

theorem structDegenerate_ne_nil (W : Type w) [cs : CoveredStructure W] :
    structDegenerate W ≠ [] :=
  cs.nonempty

section StructureVerdicts

variable {W : Type w} [cs : CoveredStructure W]

@[expose] def StructCheck.Is (c : StructCheck) (w : W) : Prop := cs.holds c w

@[expose] def StructCheck.Meets (c : StructCheck) (r : IntentRecord W) : Prop :=
  ∃ w, c.Is w ∧ r.Meets w

@[expose] def structureVerdicts (r : IntentRecord W) (bs : List Bool) : List Prop :=
  truthGoals (fun c : StructCheck => c.Meets r) (structDegenerate W) bs

@[expose] def StructureVerdicts (r : IntentRecord W) (bs : List Bool) : Prop :=
  Goals (structureVerdicts r bs)

@[expose] def intendedStructureVerdicts (r : IntentRecord W) (bs : List Bool) : Prop :=
  bs.length = (structDegenerate W).length ∧
    ∀ (i : Nat) (hb : i < bs.length) (hd : i < (structDegenerate W).length),
      (bs[i] = true ↔ ∃ w, (structDegenerate W)[i].Is w ∧
        (∀ x ∈ r.dom, x.holds w) ∧ ∀ p ∈ r.props, p.holds w)

theorem structureVerdicts_correct (r : IntentRecord W) (bs : List Bool) :
    StructureVerdicts r bs ↔ intendedStructureVerdicts r bs := by
  rw [StructureVerdicts, structureVerdicts, goals_truthGoals]
  simp only [intendedStructureVerdicts, StructCheck.Meets, IntentRecord.Meets,
    IntentRecord.Dom, IntentRecord.Props]

@[expose] def structMetBy (W : Type w) [CoveredStructure W] (bs : List Bool) : List StructCheck :=
  truthsTrue (structDegenerate W) bs

theorem mem_structMetBy {r : IntentRecord W} {bs : List Bool} (h : StructureVerdicts r bs)
    (c : StructCheck) : c ∈ structMetBy W bs ↔ c ∈ structDegenerate W ∧ c.Meets r :=
  mem_truthsTrue _ c _ bs h

theorem structMetBy_eq_nil_iff {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) :
    structMetBy W bs = [] ↔ ∀ c ∈ structDegenerate W, ¬ c.Meets r := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun c => by rw [mem_structMetBy h]; exact not_and

theorem not_meets_of_structMetBy_eq_nil {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) (he : structMetBy W bs = []) {c : StructCheck}
    (hc : c ∈ structDegenerate W) {w : W} (hw : c.Is w) : ¬ r.Meets w :=
  fun hm => (structMetBy_eq_nil_iff h).mp he c hc ⟨w, hw, hm⟩

@[expose] def StructCheck.label : StructCheck → String
  | .constOp _ _ => "the record allows a subject whose operation returns one value whatever its arguments"
  | .ignoresArg _ _ _ => "the record allows a subject whose operation ignores one of its arguments"
  | .returnsArg _ _ _ => "the record allows a subject whose operation returns one of its arguments unchanged"
  | .reachableConst => "the record allows a subject whose reachable behaviour gives one constant output"
  | .reachableFixedInAdvance => "the record allows a subject whose reachable behaviour depends only on step count"
  | .reachableHistoryBlind => "the record allows a subject whose reachable behaviour ignores its history of earlier inputs"
  | .reachableInputBlind => "the record allows a subject whose reachable behaviour ignores its current input"
  | .reachableIdle => "the record allows a subject whose reachable state never leaves its initial state"

@[expose] def StructCheck.nameAt (i : Nat) (c : StructCheck) : String :=
  String.ofList
    ('#' :: ((Codec.nat 0 ':' (by decide)).print (i + 1) ++ (' ' :: c.label.toList)))

theorem StructCheck.nameAt_inj {i j : Nat} {c₁ c₂ : StructCheck}
    (h : c₁.nameAt i = c₂.nameAt j) : i = j := by
  have hl := congrArg String.toList h
  simp only [nameAt, String.toList_ofList, List.cons.injEq, true_and] at hl
  have hp := congrArg (Codec.nat 0 ':' (by decide)).parse hl
  rw [(Codec.nat 0 ':' (by decide)).parse_print, (Codec.nat 0 ':' (by decide)).parse_print] at hp
  exact Nat.succ.inj (congrArg Prod.fst (Option.some.inj hp))

@[expose] def structConsequence (W : Type w) [CoveredStructure W]
    (i : Fin (structDegenerate W).length) : Consequence W :=
  ⟨(structDegenerate W)[i].nameAt i.val, .possibility, (structDegenerate W)[i].Is⟩

theorem structConsequence_name_inj {i j : Fin (structDegenerate W).length}
    (h : (structConsequence W i).name = (structConsequence W j).name) : i = j :=
  Fin.ext (StructCheck.nameAt_inj h)

theorem structConsequence_eq_of_name_eq {i j : Fin (structDegenerate W).length}
    (h : (structConsequence W i).name = (structConsequence W j).name) :
    structConsequence W i = structConsequence W j :=
  congrArg (structConsequence W) (structConsequence_name_inj h)

theorem structDeclined_keptBy_iff (i : Fin (structDegenerate W).length) (r : IntentRecord W) :
    (Answer.mk (structConsequence W i) .declined).KeptBy r ↔
      ¬ (structDegenerate W)[i].Meets r := by
  simp only [Answer.KeptBy, structConsequence, StructCheck.Meets]
  exact ⟨fun h ⟨w, hi, hm⟩ => h w hm hi, fun h w hm hi => h ⟨w, hi, hm⟩⟩

@[expose] def structPossibilities {r : IntentRecord W} {bs : List Bool}
    (_ : StructureVerdicts r bs) : List (Consequence W) :=
  (truthsTrue (List.finRange (structDegenerate W).length) bs).map (structConsequence W)

theorem mem_structPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) (x : Consequence W) :
    x ∈ structPossibilities h ↔
      ∃ i : Fin (structDegenerate W).length,
        (structDegenerate W)[i].Meets r ∧ x = structConsequence W i := by
  have hg : Goals (truthGoals (fun i : Fin (structDegenerate W).length =>
      (structDegenerate W)[i].Meets r) (List.finRange (structDegenerate W).length) bs) := by
    rw [goals_truthGoals]
    have hm := (goals_truthGoals (fun c : StructCheck => c.Meets r)
      (structDegenerate W) bs).mp h
    refine ⟨by simpa using hm.1, fun k hb hk => ?_⟩
    have hk' : k < (structDegenerate W).length := by simpa using hk
    simpa [List.getElem_finRange] using hm.2 k hb hk'
  simp only [structPossibilities, List.mem_map, mem_truthsTrue _ _ _ bs hg, List.mem_finRange,
    true_and]
  exact ⟨fun ⟨i, hm, e⟩ => ⟨i, hm, e.symm⟩, fun ⟨i, hm, e⟩ => ⟨i, hm, e.symm⟩⟩

theorem structPossibilities_holdsOf {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) (x : Consequence W) (hx : x ∈ structPossibilities h) :
    x.kind = .possibility ∧ x.HoldsOf r := by
  obtain ⟨i, ⟨w, hi, hm⟩, rfl⟩ := (mem_structPossibilities h x).mp hx
  exact ⟨rfl, w, hm, hi⟩

theorem map_holds_structPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) :
    (structPossibilities h).map Consequence.holds =
      (structMetBy W bs).map StructCheck.Is := by
  simp only [structPossibilities, structMetBy, List.map_map]
  have e : Consequence.holds ∘ structConsequence W =
      StructCheck.Is ∘ fun i : Fin (structDegenerate W).length => (structDegenerate W)[i] := rfl
  rw [e, ← List.map_map, map_getElem_truthsTrue_finRange]

theorem structPossibilities_names_nodup {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) :
    ((structPossibilities h).map Consequence.name).Nodup := by
  simp only [structPossibilities, List.map_map]
  exact List.Pairwise.map (Consequence.name ∘ structConsequence W)
    (fun _ _ hne heq => hne (structConsequence_name_inj heq))
    (List.Pairwise.sublist (truthsTrue_sublist _ bs) (List.nodup_finRange _))

theorem find?_structPossibilities {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) {x : Consequence W} (hx : x ∈ structPossibilities h) :
    (structPossibilities h).find? (·.name == x.name) = some x :=
  find?_eq_some_of_nodup_map (structPossibilities_names_nodup h) hx

theorem find?_map_structPossibilities {α : Type _} {r : IntentRecord W} {bs : List Bool}
    (h : StructureVerdicts r bs) (f : Consequence W → α) (name : α → String)
    (hn : ∀ c, name (f c) = c.name) {x : Consequence W} (hx : x ∈ structPossibilities h) :
    ((structPossibilities h).map f).find? (fun a => name a == x.name) = some (f x) := by
  have hnd : (((structPossibilities h).map f).map name).Nodup := by
    rw [List.map_map]
    have e : name ∘ f = Consequence.name := funext hn
    rw [e]
    exact structPossibilities_names_nodup h
  have hx' : f x ∈ (structPossibilities h).map f := List.mem_map.mpr ⟨x, hx, rfl⟩
  simpa [hn] using find?_eq_some_of_nodup_map hnd hx'

end StructureVerdicts

inductive StructWitness where
  | vacuous
  | fixed (c : StructCheck)
  | perInput (c : StructCheck)
  deriving @[expose] DecidableEq

@[expose] def structWitnesses (W : Type w) [CoveredStructure W] : List StructWitness :=
  .vacuous :: ((structDegenerate W).map .fixed ++ (structDegenerate W).map .perInput)

private theorem struct_strategy_iff {W : Type w} {q : Pair W} {P : W → Prop} :
    (∀ x, q.pre x → ∃ w, P w ∧ q.post x w) ↔
      ∃ s : (x : q.Input) → q.pre x → W, ∀ x hx, P (s x hx) ∧ q.post x (s x hx) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun p : { x : q.Input // q.pre x } => h p.1 p.2)
    exact ⟨fun x hx => f ⟨x, hx⟩, fun x hx => hf ⟨x, hx⟩⟩
  · rintro ⟨s, hs⟩ x hx
    exact ⟨s x hx, hs x hx⟩

section StructureWitnesses

variable {W : Type w} [cs : CoveredStructure W]

@[expose] def StructWitness.Meets (t : StructWitness) (q : Pair W) : Prop :=
  match t with
  | .vacuous => ∀ w, q.Met w
  | .fixed c => ∃ w, c.Is w ∧ q.Met w
  | .perInput c => ∀ x, q.pre x → ∃ w, c.Is w ∧ q.post x w

theorem StructWitness.vacuous_meets_iff (q : Pair W) :
    StructWitness.vacuous.Meets q ↔
      ∀ s : (x : q.Input) → q.pre x → W, ∀ x hx, q.post x (s x hx) :=
  ⟨fun h s x hx => h (s x hx) x hx, fun h w x hx => h (fun _ _ => w) x hx⟩

theorem StructWitness.fixed_meets_iff (q : Pair W) (c : StructCheck) :
    (StructWitness.fixed c).Meets q ↔ ∃ w, c.Is w ∧ ∀ x, q.pre x → q.post x w :=
  Iff.rfl

theorem StructWitness.perInput_meets_iff_strategy (q : Pair W) (c : StructCheck) :
    (StructWitness.perInput c).Meets q ↔
      ∃ s : (x : q.Input) → q.pre x → W, ∀ x hx, c.Is (s x hx) ∧ q.post x (s x hx) :=
  struct_strategy_iff

theorem StructWitness.perInput_meets_of_fixed {q : Pair W} {c : StructCheck}
    (h : (StructWitness.fixed c).Meets q) : (StructWitness.perInput c).Meets q :=
  let ⟨w, hw, hm⟩ := h
  fun x hx => ⟨w, hw, hm x hx⟩

theorem StructWitness.not_meets_of_unserved {q : Pair W} {x : q.Input} (hx : q.pre x)
    (h : ∀ w, ¬ q.post x w) (t : StructWitness) (hv : t ≠ .vacuous) : ¬ t.Meets q := by
  match t with
  | .vacuous => exact absurd rfl hv
  | .fixed _ => exact fun ⟨w, _, hm⟩ => h w (hm x hx)
  | .perInput _ => exact fun hm => let ⟨w, _, hp⟩ := hm x hx; h w hp

theorem StructWitness.vacuous_not_meets_of_unserved {q : Pair W} {x : q.Input} (hx : q.pre x)
    (hw : Nonempty W) (h : ∀ w, ¬ q.post x w) : ¬ StructWitness.vacuous.Meets q := by
  obtain ⟨w₀⟩ := hw
  exact fun hm => h w₀ (hm w₀ x hx)

theorem mem_structWitnesses_iff (t : StructWitness) :
    t ∈ structWitnesses W ↔
      t = .vacuous ∨
        (∃ c, c ∈ structDegenerate W ∧ t = .fixed c) ∨
        (∃ c, c ∈ structDegenerate W ∧ t = .perInput c) := by
  simp only [structWitnesses, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr ⟨c, hc, rfl⟩)
  · rintro (rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr ⟨c, hc, rfl⟩)

theorem length_structWitnesses (W : Type w) [CoveredStructure W] :
    (structWitnesses W).length = 1 + 2 * (structDegenerate W).length := by
  simp [structWitnesses]
  omega

theorem StructWitness.vacuous_mem : StructWitness.vacuous ∈ structWitnesses W :=
  (mem_structWitnesses_iff _).mpr (.inl rfl)

theorem StructWitness.fixed_mem {c : StructCheck} (hc : c ∈ structDegenerate W) :
    StructWitness.fixed c ∈ structWitnesses W :=
  (mem_structWitnesses_iff _).mpr (.inr (.inl ⟨c, hc, rfl⟩))

theorem StructWitness.perInput_mem {c : StructCheck} (hc : c ∈ structDegenerate W) :
    StructWitness.perInput c ∈ structWitnesses W :=
  (mem_structWitnesses_iff _).mpr (.inr (.inr ⟨c, hc, rfl⟩))

theorem structWitnesses_ne_nil (W : Type w) [CoveredStructure W] : structWitnesses W ≠ [] :=
  List.ne_nil_of_mem StructWitness.vacuous_mem

@[expose] def Pair.StructureMetTrivially (q : Pair W) : Prop :=
  (∀ s : (x : q.Input) → q.pre x → W, ∀ x hx, q.post x (s x hx)) ∨
    (∃ c ∈ structDegenerate W, ∃ w, c.Is w ∧ ∀ x, q.pre x → q.post x w) ∨
    ∃ c ∈ structDegenerate W, ∃ s : (x : q.Input) → q.pre x → W,
      ∀ x hx, c.Is (s x hx) ∧ q.post x (s x hx)

theorem structureMetTrivially_iff (q : Pair W) :
    q.StructureMetTrivially ↔ ∃ t ∈ structWitnesses W, t.Meets q := by
  constructor
  · rintro (h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨.vacuous, StructWitness.vacuous_mem, (StructWitness.vacuous_meets_iff q).mpr h⟩
    · exact ⟨.fixed c, StructWitness.fixed_mem hc, h⟩
    · exact ⟨.perInput c, StructWitness.perInput_mem hc,
        (StructWitness.perInput_meets_iff_strategy q c).mpr h⟩
  · rintro ⟨t, ht, hm⟩
    rcases (mem_structWitnesses_iff t).mp ht with rfl | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact .inl ((StructWitness.vacuous_meets_iff q).mp hm)
    · exact .inr (.inl ⟨c, hc, hm⟩)
    · exact .inr (.inr ⟨c, hc, (StructWitness.perInput_meets_iff_strategy q c).mp hm⟩)

@[expose] def structureWitnessVerdicts (q : Pair W) (bs : List Bool) : List Prop :=
  truthGoals (fun t : StructWitness => t.Meets q) (structWitnesses W) bs

@[expose] def StructureWitnessVerdicts (q : Pair W) (bs : List Bool) : Prop :=
  Goals (structureWitnessVerdicts q bs)

@[expose] def intendedStructureWitnessVerdicts (q : Pair W) (bs : List Bool) : Prop :=
  bs.length = (structWitnesses W).length ∧
    ∀ (i : Nat) (hb : i < bs.length) (hd : i < (structWitnesses W).length),
      (bs[i] = true ↔ (structWitnesses W)[i].Meets q)

theorem structureWitnessVerdicts_correct (q : Pair W) (bs : List Bool) :
    StructureWitnessVerdicts q bs ↔ intendedStructureWitnessVerdicts q bs :=
  goals_truthGoals _ _ bs

@[expose] def structReported (W : Type w) [CoveredStructure W] (bs : List Bool) :
    List StructWitness :=
  truthsTrue (structWitnesses W) bs

theorem mem_structReported {q : Pair W} {bs : List Bool} (h : StructureWitnessVerdicts q bs)
    (t : StructWitness) : t ∈ structReported W bs ↔ t ∈ structWitnesses W ∧ t.Meets q :=
  mem_truthsTrue _ t _ bs h

theorem structReported_eq_nil_iff {q : Pair W} {bs : List Bool}
    (h : StructureWitnessVerdicts q bs) :
    structReported W bs = [] ↔ ¬ q.StructureMetTrivially := by
  rw [List.eq_nil_iff_forall_not_mem, structureMetTrivially_iff]
  constructor
  · rintro hn ⟨t, ht, hm⟩
    exact hn t ((mem_structReported h t).mpr ⟨ht, hm⟩)
  · intro hn t ht
    exact hn ⟨t, (mem_structReported h t).mp ht⟩

end StructureWitnesses

end LeanIntent
