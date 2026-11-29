module

public import LeanIntent.Execution
public import LeanIntent.Codec.Text

public section

namespace LeanIntent.Execution

open Lean (Name)
open Implementation (Constant)

structure Request where
  name : Name
  root : Name
  targets : List Constant
  deriving @[expose] DecidableEq, Repr

structure Inputs where
  deliverables : List Name
  implementations : List (Name × Constant)
  awaiting : List Name
  claims : List Claim
  noncomputables : List Constant
  deriving @[expose] DecidableEq, Repr

inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Paired R [] []
  | cons {a b as bs} : R a b → Paired R as bs → Paired R (a :: as) (b :: bs)

@[expose] def targetsFor (is : List (Name × Constant)) (cls : List Claim)
    (executable : Name) : List Constant :=
  ((cls.filter (·.executable == executable)).flatMap fun cl =>
    is.filterMap fun (d, c) => if cl.deliverable == some d then some c else none).eraseDups

@[expose] def requestFor (inputs : Inputs) (name root : Name) : Request :=
  ⟨name, root, targetsFor inputs.implementations inputs.claims name⟩

@[expose] def requests (inputs : Inputs) (exes : List (Name × Name)) : List Request :=
  exes.map fun (name, root) => requestFor inputs name root

@[expose] def MatchesOnTargets (is : List (Name × Constant)) (cls : List Claim)
    (e₁ e₂ : Executable) : Prop :=
  e₁.name = e₂.name ∧ e₁.root = e₂.root ∧ e₁.entry = e₂.entry ∧
    ∀ c ∈ targetsFor is cls e₁.name, c ∈ e₁.reaches ↔ c ∈ e₂.reaches

@[expose] def validateResponse (req : Request) (exe : Executable) : Except String Executable :=
  if exe.name != req.name then
    .error s!"worker returned executable {exe.name}, expected {req.name}"
  else if exe.root != req.root then
    .error s!"worker returned root module {exe.root} for {req.name}, expected {req.root}"
  else if !exe.entry && !exe.reaches.isEmpty then
    .error s!"worker reported reached implementations for {req.name} without an entry point"
  else if !exe.reaches.all req.targets.contains then
    .error s!"worker reported a reached implementation not requested for {req.name}"
  else
    .ok exe

@[expose] def validateResponses :
    List Request → List Executable → Except String (List Executable)
  | [], [] => .ok []
  | req :: reqs, exe :: exes => do
    let v ← validateResponse req exe
    let vs ← validateResponses reqs exes
    return v :: vs
  | _ :: _, [] => .error "worker returned fewer executables than requested"
  | [], _ :: _ => .error "worker returned more executables than requested"

@[expose] def Inputs.strictReport (inputs : Inputs) (es : List Executable)
    (exempt : List Name := []) : Report :=
  Execution.strictReport inputs.deliverables inputs.implementations inputs.awaiting es
    inputs.claims inputs.noncomputables exempt

@[expose] def Inputs.report (inputs : Inputs) (es : List Executable) (strict : Bool := false) :
    Report :=
  if strict then
    inputs.strictReport es []
  else
    Execution.report inputs.deliverables inputs.implementations inputs.awaiting es inputs.claims

@[expose] def finish (inputs : Inputs) (exes : List (Name × Name)) (es : List Executable)
    (strict : Bool := false) : Except String Report := do
  let verified ← validateResponses (requests inputs exes) es
  return inputs.report verified strict

@[expose] def finishStrict (inputs : Inputs) (exes : List (Name × Name)) (es : List Executable)
    (exempt : List Name := []) : Except String Report := do
  let verified ← validateResponses (requests inputs exes) es
  return inputs.strictReport verified exempt

section Protocol

theorem flatMap_congr_mem {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mem_targetsFor {is : List (Name × Constant)} {cls : List Claim}
    {x : Name} {c : Constant} :
    c ∈ targetsFor is cls x ↔
      ∃ cl ∈ cls, cl.executable = x ∧ ∃ d, cl.deliverable = some d ∧ (d, c) ∈ is := by
  unfold targetsFor
  rw [List.mem_eraseDups]
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_filterMap]
  constructor
  · rintro ⟨cl, ⟨hcl, hxe⟩, ⟨d, c'⟩, hdc, heq⟩
    by_cases hcd : cl.deliverable = some d
    · simp only [hcd, ite_true, Option.some.injEq] at heq
      subst heq
      exact ⟨cl, hcl, hxe, d, hcd, hdc⟩
    · simp [hcd] at heq
  · rintro ⟨cl, hcl, hxe, d, hcd, hdc⟩
    exact ⟨cl, ⟨hcl, hxe⟩, (d, c), hdc, by simp [hcd]⟩

theorem paired_named {is : List (Name × Constant)} {cls : List Claim} {x : Name}
    {es₁ es₂ : List Executable} (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    Paired (fun e₁ e₂ => e₁.name = x ∧ MatchesOnTargets is cls e₁ e₂)
      (named es₁ x) (named es₂ x) := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih =>
    unfold named
    simp only [List.filter_cons, hm.1]
    split
    · rename_i heq
      exact .cons ⟨hm.1.trans (beq_iff_eq.mp heq), hm⟩ ih
    · exact ih

theorem named_eq_nil_congr {is : List (Name × Constant)} {cls : List Claim} {x : Name}
    {es₁ es₂ : List Executable} (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    named es₁ x = [] ↔ named es₂ x = [] := by
  have hnamed := paired_named (x := x) h
  generalize named es₁ x = l₁ at hnamed ⊢
  generalize named es₂ x = l₂ at hnamed ⊢
  cases hnamed <;> simp

theorem map_const_filter_congr {α β : Type} {R : α → α → Prop} {p₁ p₂ : α → Bool}
    {v : β} {xs₁ xs₂ : List α} (h : Paired R xs₁ xs₂)
    (hp : ∀ a₁ a₂, R a₁ a₂ → p₁ a₁ = p₂ a₂) :
    (xs₁.filter p₁).map (fun _ => v) = (xs₂.filter p₂).map (fun _ => v) := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.filter_cons, hp _ _ hr]
    split
    · simp [ih]
    · exact ih

theorem flatMap_exeFindings_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    es₁.flatMap exeFindings = es₂.flatMap exeFindings := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    simp only [List.flatMap_cons, exeFindings, hm.1, hm.2.1, hm.2.2.1, ih]

theorem claimFindings_congr {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) {cl : Claim} (hcl : cl ∈ cls) :
    claimFindings ds is as es₁ cl = claimFindings ds is as es₂ cl := by
  unfold claimFindings
  cases hdel : cl.deliverable with
  | none => rfl
  | some d =>
    simp only
    split
    · rfl
    · by_cases hx : named es₁ cl.executable = []
      · have hx₂ : named es₂ cl.executable = [] := (named_eq_nil_congr h).mp hx
        simp [hx, hx₂]
      · have hx₂ : named es₂ cl.executable ≠ [] := fun h2 => hx ((named_eq_nil_congr h).mpr h2)
        simp only [hx, hx₂, ↓reduceIte]
        split
        · rfl
        · split
          · rfl
          · refine flatMap_congr_mem fun c hc => ?_
            have hmem : c ∈ targetsFor is cls cl.executable :=
              mem_targetsFor.mpr ⟨cl, hcl, rfl, d, hdel, mem_implementationsOf.mp hc⟩
            unfold missing
            refine map_const_filter_congr (paired_named (x := cl.executable) h)
              fun e₁ e₂ ⟨hne, hm⟩ => ?_
            have hiff : c ∈ e₁.reaches ↔ c ∈ e₂.reaches := hm.2.2.2 c (hne ▸ hmem)
            simp [hm.2.2.1, hiff]

theorem claimReached_congr {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) {cl : Claim} (hcl : cl ∈ cls) :
    claimReached ds is as es₁ cl = claimReached ds is as es₂ cl := by
  unfold claimReached
  cases hdel : cl.deliverable with
  | none => rfl
  | some d =>
    simp only
    split
    · refine flatMap_congr_mem fun c hc => ?_
      have hmem : c ∈ targetsFor is cls cl.executable :=
        mem_targetsFor.mpr ⟨cl, hcl, rfl, d, hdel, mem_implementationsOf.mp hc⟩
      refine map_const_filter_congr (paired_named (x := cl.executable) h)
        fun e₁ e₂ ⟨hne, hm⟩ => ?_
      have hiff : c ∈ e₁.reaches ↔ c ∈ e₂.reaches := hm.2.2.2 c (hne ▸ hmem)
      simp [hm.2.2.1, hiff]
    · rfl

theorem idleFindings_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    idleFindings es₁ cls exempt = idleFindings es₂ cls exempt := by
  unfold idleFindings
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    simp only [List.filter_cons, hm.1]
    split
    · simp only [List.map_cons, hm.1, ih]
    · exact ih

theorem any_name_congr {is : List (Name × Constant)} {cls : List Claim} {x : Name}
    {es₁ es₂ : List Executable} (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    es₁.any (·.name == x) = es₂.any (·.name == x) := by
  induction h with
  | nil => rfl
  | cons hm _ ih => simp [hm.1, ih]

theorem unknownExemptionFindings_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    unknownExemptionFindings es₁ exempt = unknownExemptionFindings es₂ exempt := by
  unfold unknownExemptionFindings
  congr 1
  refine List.filter_congr fun x _ => ?_
  rw [any_name_congr h]

theorem exemptFindings_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    exemptFindings es₁ cls exempt = exemptFindings es₂ cls exempt := by
  unfold exemptFindings
  rw [unknownExemptionFindings_congr h]

theorem idle_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    (es₁.filter fun e => !cls.any (·.executable == e.name)).map (·.name) =
      (es₂.filter fun e => !cls.any (·.executable == e.name)).map (·.name) := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    simp only [List.filter_cons, hm.1]
    split
    · simp only [List.map_cons, hm.1, ih]
    · exact ih

theorem findings_congr_targets {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    findings ds is as es₁ cls = findings ds is as es₂ cls := by
  unfold findings
  rw [flatMap_exeFindings_congr h, flatMap_congr_mem fun cl hcl => claimFindings_congr h hcl]

theorem report_congr_targets {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    report ds is as es₁ cls = report ds is as es₂ cls := by
  unfold report
  rw [findings_congr_targets h, flatMap_congr_mem fun cl hcl => claimReached_congr h hcl,
    idle_congr h]

theorem strictFindings_congr_targets {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable} {ncs : List Constant} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    strictFindings ds is as es₁ cls ncs exempt = strictFindings ds is as es₂ cls ncs exempt := by
  unfold strictFindings
  rw [findings_congr_targets h, idleFindings_congr h, exemptFindings_congr h]

theorem strictIdle_congr {is : List (Name × Constant)} {cls : List Claim}
    {es₁ es₂ : List Executable} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    (es₁.filter fun e => !exempt.contains e.name && !cls.any (·.executable == e.name)).map
        (·.name) =
      (es₂.filter fun e => !exempt.contains e.name && !cls.any (·.executable == e.name)).map
        (·.name) := by
  induction h with
  | nil => rfl
  | cons hm _ ih =>
    simp only [List.filter_cons, hm.1]
    split
    · simp only [List.map_cons, hm.1, ih]
    · exact ih

theorem strictReport_congr_targets {ds : List Name} {is : List (Name × Constant)} {as : List Name}
    {cls : List Claim} {es₁ es₂ : List Executable} {ncs : List Constant} {exempt : List Name}
    (h : Paired (MatchesOnTargets is cls) es₁ es₂) :
    strictReport ds is as es₁ cls ncs exempt = strictReport ds is as es₂ cls ncs exempt := by
  unfold strictReport
  rw [report_congr_targets h, strictFindings_congr_targets h, strictIdle_congr h]

theorem validateResponse_eq_ok_iff {req : Request} {exe out : Executable} :
    validateResponse req exe = .ok out ↔
      out = exe ∧ exe.name = req.name ∧ exe.root = req.root ∧
        (exe.entry = false → exe.reaches = []) ∧
        ∀ c ∈ exe.reaches, c ∈ req.targets := by
  unfold validateResponse
  by_cases hn : exe.name = req.name
  · by_cases hr : exe.root = req.root
    · by_cases he : (!exe.entry && !exe.reaches.isEmpty) = true
      · simp only [hn, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he,
          reduceCtorEq, false_iff, not_and]
        intro _ _ _ hEntry _
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at he
        exact he.2 (hEntry he.1)
      · have hEntry : exe.entry = false → exe.reaches = [] := by
          intro hf
          cases hre : exe.reaches with
          | nil => rfl
          | cons c cs => exact absurd (by simp [hf, hre]) he
        by_cases hall : exe.reaches.all req.targets.contains = true
        · simp only [hn, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he, hall,
            Bool.not_true, Except.ok.injEq, true_and]
          have hmem : ∀ c ∈ exe.reaches, c ∈ req.targets := fun c hc =>
            List.contains_iff_mem.mp (List.all_eq_true.mp hall c hc)
          exact ⟨fun h => ⟨h.symm, hEntry, hmem⟩, fun ⟨h, _, _⟩ => h.symm⟩
        · have hallf : exe.reaches.all req.targets.contains = false := Bool.eq_false_iff.mpr hall
          simp only [hn, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, he, hallf,
            Bool.not_false, reduceCtorEq, false_iff, not_and]
          intro _ _ _ _ hmem
          exact hall (List.all_eq_true.mpr fun c hc => List.contains_iff_mem.mpr (hmem c hc))
    · simp [hn, hr]
  · simp [hn]

theorem validateResponses_eq_ok_iff :
    (reqs : List Request) → (es : List Executable) → {out : List Executable} →
    validateResponses reqs es = .ok out ↔
      out = es ∧ Paired (fun req exe => validateResponse req exe = .ok exe) reqs es
  | [], [], out => by
    unfold validateResponses
    exact ⟨fun h => ⟨(Except.ok.inj h).symm, .nil⟩, fun ⟨h, _⟩ => by rw [h]⟩
  | _ :: _, [], _ => by
    unfold validateResponses
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h
  | [], _ :: _, _ => by
    unfold validateResponses
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h
  | req :: reqs, exe :: exes, out => by
    unfold validateResponses
    simp only [bind, Except.bind, pure, Except.pure]
    cases hv : validateResponse req exe with
    | error msg =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hf
      cases hf with
      | cons hhead _ => rw [hv] at hhead; cases hhead
    | ok v =>
      have hveq : v = exe := (validateResponse_eq_ok_iff.mp hv).1
      subst hveq
      cases hvs : validateResponses reqs exes with
      | error msg =>
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ hf
        cases hf with
        | cons _ htail =>
          have hok := (validateResponses_eq_ok_iff reqs exes).mpr ⟨rfl, htail⟩
          rw [hvs] at hok
          cases hok
      | ok vs =>
        obtain ⟨rfl, htail⟩ := (validateResponses_eq_ok_iff reqs exes).mp hvs
        simp only [Except.ok.injEq]
        exact ⟨fun h => ⟨h.symm, .cons hv htail⟩, fun ⟨h, _⟩ => h.symm⟩

theorem finish_eq_ok_iff {inputs : Inputs} {exes : List (Name × Name)} {es : List Executable}
    {strict : Bool} {r : Report} :
    finish inputs exes es strict = .ok r ↔
      r = inputs.report es strict ∧
        Paired (fun req exe => validateResponse req exe = .ok exe)
          (requests inputs exes) es := by
  unfold finish
  simp only [bind, Except.bind, pure, Except.pure]
  cases h : validateResponses (requests inputs exes) es with
  | error msg =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ hf
    have hok := (validateResponses_eq_ok_iff (requests inputs exes) es).mpr ⟨rfl, hf⟩
    rw [h] at hok
    cases hok
  | ok vs =>
    obtain ⟨rfl, hf⟩ := (validateResponses_eq_ok_iff (requests inputs exes) es).mp h
    simp only [Except.ok.injEq]
    exact ⟨fun heq => ⟨heq.symm, hf⟩, fun ⟨heq, _⟩ => heq.symm⟩

theorem finish_findings_eq_nil_iff {inputs : Inputs} {exes : List (Name × Name)}
    {es : List Executable} {r : Report} (h : finish inputs exes es false = .ok r) :
    r.findings = [] ↔
      Accounted inputs.deliverables inputs.implementations inputs.awaiting es inputs.claims := by
  obtain ⟨rfl, _⟩ := finish_eq_ok_iff.mp h
  simpa [Inputs.report, report] using findings_eq_nil_iff

theorem finish_strictFindings_eq_nil_iff {inputs : Inputs} {exes : List (Name × Name)}
    {es : List Executable} {r : Report} (h : finish inputs exes es true = .ok r) :
    r.findings = [] ↔
      StrictAccounted inputs.deliverables inputs.implementations inputs.awaiting es inputs.claims
        inputs.noncomputables := by
  obtain ⟨rfl, _⟩ := finish_eq_ok_iff.mp h
  simpa [Inputs.report, Inputs.strictReport, strictReport] using strictFindings_eq_nil_iff

theorem finishStrict_eq_ok_iff {inputs : Inputs} {exes : List (Name × Name)}
    {es : List Executable} {exempt : List Name} {r : Report} :
    finishStrict inputs exes es exempt = .ok r ↔
      r = inputs.strictReport es exempt ∧
        Paired (fun req exe => validateResponse req exe = .ok exe)
          (requests inputs exes) es := by
  unfold finishStrict
  simp only [bind, Except.bind, pure, Except.pure]
  cases h : validateResponses (requests inputs exes) es with
  | error msg =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ hf
    have hok := (validateResponses_eq_ok_iff (requests inputs exes) es).mpr ⟨rfl, hf⟩
    rw [h] at hok
    cases hok
  | ok vs =>
    obtain ⟨rfl, hf⟩ := (validateResponses_eq_ok_iff (requests inputs exes) es).mp h
    simp only [Except.ok.injEq]
    exact ⟨fun heq => ⟨heq.symm, hf⟩, fun ⟨heq, _⟩ => heq.symm⟩

theorem finishStrict_nil_eq_finish {inputs : Inputs} {exes : List (Name × Name)}
    {es : List Executable} : finishStrict inputs exes es [] = finish inputs exes es true := by
  simp [finishStrict, finish, Inputs.report]

theorem finishStrict_findings_eq_nil_iff {inputs : Inputs} {exes : List (Name × Name)}
    {es : List Executable} {exempt : List Name} {r : Report}
    (h : finishStrict inputs exes es exempt = .ok r) :
    r.findings = [] ↔
      StrictAccountedWith inputs.deliverables inputs.implementations inputs.awaiting es
        inputs.claims inputs.noncomputables exempt := by
  obtain ⟨rfl, _⟩ := finishStrict_eq_ok_iff.mp h
  simpa [Inputs.strictReport, strictReport] using strictFindingsWith_eq_nil_iff

end Protocol

@[expose] def nameParts : Name → List (String ⊕ Nat)
  | .anonymous => []
  | .str p s => nameParts p ++ [.inl s]
  | .num p k => nameParts p ++ [.inr k]

@[expose] def ofNameParts (ps : List (String ⊕ Nat)) : Name :=
  ps.foldl (fun n part => match part with | .inl s => .str n s | .inr k => .num n k) .anonymous

theorem ofNameParts_nameParts (n : Name) : ofNameParts (nameParts n) = n := by
  induction n with
  | anonymous => rfl
  | str p s ih =>
    unfold nameParts ofNameParts
    rw [List.foldl_append]
    exact congrArg (Name.str · s) ih
  | num p k ih =>
    unfold nameParts ofNameParts
    rw [List.foldl_append]
    exact congrArg (Name.num · k) ih

@[expose] def namePartCodec : Codec (String ⊕ Nat) :=
  Codec.sum chars!"s " chars!"n " (by decide) (by decide) (by decide)
    Codec.line (Codec.nat 0 '\n' (by decide))

@[expose] def nameCodec : Codec Name :=
  Codec.map (Codec.list namePartCodec) nameParts (fun ps => some (ofNameParts ps))
    (fun n => by simp [ofNameParts_nameParts])

@[expose] def boolCodec : Codec Bool :=
  Codec.keywords (fun b => if b then chars!"true\n" else chars!"false\n") [false, true]
    (fun b => by cases b <;> simp)
    (fun a _ b _ h => by cases a <;> cases b <;> simp_all [Diverge])
    (fun b => by cases b <;> decide)

@[expose] def optionNameCodec : Codec (Option Name) :=
  Codec.option chars!"none\n" chars!"some\n" (by decide) (by decide) (by decide) nameCodec

@[expose] def constantCodec : Codec Constant :=
  Codec.map (Codec.seq nameCodec nameCodec)
    (fun c => (c.module, c.name)) (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

@[expose] def claimCodec : Codec Claim :=
  Codec.map (Codec.seq nameCodec (Codec.seq optionNameCodec nameCodec))
    (fun cl => (cl.name, cl.deliverable, cl.executable))
    (fun (n, d, x) => some ⟨n, d, x⟩) (fun _ => rfl)

@[expose] def requestCodec : Codec Request :=
  Codec.keyed chars!"lean-intent-exec-request-v1\n" (by decide) <|
    Codec.map (Codec.seq nameCodec (Codec.seq nameCodec (Codec.list constantCodec)))
      (fun r => (r.name, r.root, r.targets))
      (fun (n, root, ts) => some ⟨n, root, ts⟩) (fun _ => rfl)

@[expose] def executableCodec : Codec Executable :=
  Codec.keyed chars!"lean-intent-exec-response-v1\n" (by decide) <|
    Codec.map
      (Codec.seq nameCodec (Codec.seq nameCodec (Codec.seq boolCodec (Codec.list constantCodec))))
      (fun e => (e.name, e.root, e.entry, e.reaches))
      (fun (n, root, entry, rs) => some ⟨n, root, entry, rs⟩) (fun _ => rfl)

@[expose] def inputsCodec : Codec Inputs :=
  Codec.keyed chars!"lean-intent-exec-inputs-v1\n" (by decide) <|
    Codec.map
      (Codec.seq (Codec.list nameCodec)
        (Codec.seq (Codec.list (Codec.seq nameCodec constantCodec))
          (Codec.seq (Codec.list nameCodec)
            (Codec.seq (Codec.list claimCodec) (Codec.list constantCodec)))))
      (fun i => (i.deliverables, i.implementations, i.awaiting, i.claims, i.noncomputables))
      (fun (ds, is, as, cls, ncs) => some ⟨ds, is, as, cls, ncs⟩) (fun _ => rfl)

@[expose] def modulesCodec : Codec (List Name) :=
  Codec.keyed chars!"lean-intent-exec-modules-v1\n" (by decide) (Codec.list nameCodec)

@[expose] def encodeWith {α : Type} (c : Codec α) (a : α) : String :=
  String.ofList (c.print a)

@[expose] def decodeWith {α : Type} (label : String) (c : Codec α) (s : String) :
    Except String α :=
  match c.read s.toList with
  | some a => .ok a
  | none => .error s!"malformed {label} payload"

@[expose] def encodeRequest (req : Request) : String :=
  encodeWith requestCodec req

@[expose] def decodeRequest (s : String) : Except String Request :=
  decodeWith "execution request" requestCodec s

@[expose] def encodeExecutable (exe : Executable) : String :=
  encodeWith executableCodec exe

@[expose] def decodeExecutable (s : String) : Except String Executable :=
  decodeWith "execution response" executableCodec s

@[expose] def encodeInputs (inputs : Inputs) : String :=
  encodeWith inputsCodec inputs

@[expose] def decodeInputs (s : String) : Except String Inputs :=
  decodeWith "execution inputs" inputsCodec s

@[expose] def encodeModules (mods : List Name) : String :=
  encodeWith modulesCodec mods

@[expose] def decodeModules (s : String) : Except String (List Name) :=
  decodeWith "execution modules" modulesCodec s

section Wire

theorem decodeWith_eq_ok_iff {α : Type} (label : String) (c : Codec α) (s : String) (a : α) :
    decodeWith label c s = .ok a ↔ encodeWith c a = s := by
  unfold decodeWith encodeWith
  cases hr : c.read s.toList with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro h
    have hlist : c.print a = s.toList := by
      have := congrArg String.toList h
      simpa [String.toList_ofList] using this
    have hsome := (c.read_eq_some_iff s.toList a).mpr hlist
    rw [hr] at hsome
    cases hsome
  | some b =>
    simp only [Except.ok.injEq]
    have hb : c.print b = s.toList := (c.read_eq_some_iff s.toList b).mp hr
    constructor
    · rintro rfl
      rw [hb, String.ofList_toList]
    · intro h
      have ha : c.print a = s.toList := by
        have := congrArg String.toList h
        simpa [String.toList_ofList] using this
      exact c.print_injective (hb.trans ha.symm)

theorem decodeWith_encodeWith {α : Type} (label : String) (c : Codec α) (a : α) :
    decodeWith label c (encodeWith c a) = .ok a :=
  (decodeWith_eq_ok_iff label c (encodeWith c a) a).mpr rfl

theorem encodeWith_injective {α : Type} (c : Codec α) {a b : α}
    (h : encodeWith c a = encodeWith c b) : a = b :=
  c.print_injective (by
    have := congrArg String.toList h
    simpa [encodeWith, String.toList_ofList] using this)

theorem decodeRequest_eq_ok_iff (s : String) (req : Request) :
    decodeRequest s = .ok req ↔ encodeRequest req = s :=
  decodeWith_eq_ok_iff "execution request" requestCodec s req

theorem decodeRequest_encodeRequest (req : Request) :
    decodeRequest (encodeRequest req) = .ok req :=
  decodeWith_encodeWith "execution request" requestCodec req

theorem encodeRequest_injective {a b : Request} (h : encodeRequest a = encodeRequest b) : a = b :=
  encodeWith_injective requestCodec h

theorem decodeExecutable_eq_ok_iff (s : String) (exe : Executable) :
    decodeExecutable s = .ok exe ↔ encodeExecutable exe = s :=
  decodeWith_eq_ok_iff "execution response" executableCodec s exe

theorem decodeExecutable_encodeExecutable (exe : Executable) :
    decodeExecutable (encodeExecutable exe) = .ok exe :=
  decodeWith_encodeWith "execution response" executableCodec exe

theorem encodeExecutable_injective {a b : Executable}
    (h : encodeExecutable a = encodeExecutable b) : a = b :=
  encodeWith_injective executableCodec h

theorem decodeInputs_eq_ok_iff (s : String) (inputs : Inputs) :
    decodeInputs s = .ok inputs ↔ encodeInputs inputs = s :=
  decodeWith_eq_ok_iff "execution inputs" inputsCodec s inputs

theorem decodeInputs_encodeInputs (inputs : Inputs) :
    decodeInputs (encodeInputs inputs) = .ok inputs :=
  decodeWith_encodeWith "execution inputs" inputsCodec inputs

theorem encodeInputs_injective {a b : Inputs} (h : encodeInputs a = encodeInputs b) : a = b :=
  encodeWith_injective inputsCodec h

theorem decodeModules_eq_ok_iff (s : String) (mods : List Name) :
    decodeModules s = .ok mods ↔ encodeModules mods = s :=
  decodeWith_eq_ok_iff "execution modules" modulesCodec s mods

theorem decodeModules_encodeModules (mods : List Name) :
    decodeModules (encodeModules mods) = .ok mods :=
  decodeWith_encodeWith "execution modules" modulesCodec mods

theorem encodeModules_injective {a b : List Name}
    (h : encodeModules a = encodeModules b) : a = b :=
  encodeWith_injective modulesCodec h

end Wire

end LeanIntent.Execution
