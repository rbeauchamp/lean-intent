module

public section

namespace LeanIntent.Required

@[expose] def dotParts : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '.' then [] :: dotParts cs
    else
      match dotParts cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

@[expose] def dotJoin : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: q :: ps => p ++ '.' :: dotJoin (q :: ps)

theorem dotParts_ne_nil (cs : List Char) : dotParts cs ≠ [] := by
  cases cs with
  | nil => simp [dotParts]
  | cons c cs =>
    unfold dotParts
    split
    · simp
    · split <;> simp

theorem dotJoin_dotParts (cs : List Char) : dotJoin (dotParts cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold dotParts
    split
    · rename_i hc
      match h : dotParts cs with
      | [] => exact absurd h (dotParts_ne_nil cs)
      | q :: ps => rw [h] at ih; simp [dotJoin, ih, hc]
    · match h : dotParts cs with
      | [] => exact absurd h (dotParts_ne_nil cs)
      | [p] => rw [h] at ih; simp_all [dotJoin]
      | p :: q :: ps => rw [h] at ih; simp only [dotJoin] at ih ⊢; simp [ih]

theorem mem_dotParts {c : Char} {cs : List Char} (h : c ∈ cs) :
    c = '.' ∨ ∃ p ∈ dotParts cs, c ∈ p := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    unfold dotParts
    rcases List.mem_cons.mp h with rfl | h
    · split
      · rename_i hc; exact .inl hc
      · split <;> exact .inr ⟨_, List.mem_cons_self, List.mem_cons_self⟩
    · rcases ih h with hc | ⟨p, hp, hcp⟩
      · exact .inl hc
      · refine .inr ?_
        split
        · exact ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
        · split
          · rename_i hnil; rw [hnil] at hp; simp at hp
          · rename_i q ps hq
            rw [hq] at hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ hcp⟩
            · exact ⟨p, List.mem_cons_of_mem _ hp, hcp⟩

@[expose] def isPart : List Char → Bool
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c == '_' || c == '\''

@[expose] def isPackagePart : List Char → Bool
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '\''

theorem isPackagePart_of_isPart {p : List Char} (h : isPart p = true) :
    isPackagePart p = true := by
  cases p with
  | nil => simp [isPart] at h
  | cons c cs =>
    simp only [isPart, isPackagePart, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h ⊢
    refine ⟨h.1, fun d hd => ?_⟩
    rcases h.2 d hd with (ha | hu) | hq
    · exact .inl (.inl (.inl ha))
    · exact .inl (.inl (.inr hu))
    · exact .inr hq

@[expose] def nameOf (ps : List (List Char)) : Lean.Name :=
  ps.foldl (fun n p => .str n (String.ofList p)) .anonymous

@[expose] def partsOf : Lean.Name → List (List Char)
  | .anonymous => []
  | .str n s => partsOf n ++ [s.toList]
  | .num n _ => partsOf n

theorem partsOf_foldl (n : Lean.Name) (ps : List (List Char)) :
    partsOf (ps.foldl (fun n p => .str n (String.ofList p)) n) = partsOf n ++ ps := by
  induction ps generalizing n with
  | nil => simp
  | cons p ps ih => simp [ih, partsOf, String.toList_ofList]

theorem partsOf_nameOf (ps : List (List Char)) : partsOf (nameOf ps) = ps := by
  simp [nameOf, partsOf_foldl, partsOf]

@[expose] def moduleName? (s : String) : Option Lean.Name :=
  if (dotParts s.toList).all isPart then some (nameOf (dotParts s.toList)) else none

@[expose] def packageName? (s : String) : Option Lean.Name :=
  if (dotParts s.toList).all isPackagePart then some (nameOf (dotParts s.toList)) else none

@[expose] def packageIdOf (n : Lean.Name) : String :=
  String.ofList (dotJoin (partsOf n))

@[expose] def packageId? (s : String) : Option String :=
  (packageName? s).map packageIdOf

section

variable {s t id : String} {n : Lean.Name}

theorem moduleName?_parts (h : moduleName? s = some n) : partsOf n = dotParts s.toList := by
  unfold moduleName? at h
  split at h
  · rw [← Option.some.inj h, partsOf_nameOf]
  · exact absurd h (by simp)

theorem moduleName?_isPart (h : moduleName? s = some n) :
    ∀ p ∈ dotParts s.toList, isPart p = true := by
  unfold moduleName? at h
  split at h
  · rename_i hall; exact List.all_eq_true.mp hall
  · exact absurd h (by simp)

theorem moduleName?_inj (hs : moduleName? s = some n) (ht : moduleName? t = some n) : s = t := by
  apply String.toList_injective
  rw [← dotJoin_dotParts s.toList, ← dotJoin_dotParts t.toList, ← moduleName?_parts hs,
    ← moduleName?_parts ht]

theorem moduleName?_chars (h : moduleName? s = some n) {c : Char} (hc : c ∈ s.toList) :
    c = '.' ∨ c.isAlphanum = true ∨ c = '_' ∨ c = '\'' := by
  rcases mem_dotParts hc with hd | ⟨p, hp, hcp⟩
  · exact .inl hd
  · have hpart := moduleName?_isPart h p hp
    match p, hpart, hcp with
    | d :: ds, hpart, hcp =>
      simp only [isPart, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hpart
      rcases List.mem_cons.mp hcp with rfl | hcd
      · exact .inr (.inl (by simp [Char.isAlphanum, hpart.1]))
      · rcases hpart.2 c hcd with (ha | hu) | hq
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inl hu))
        · exact .inr (.inr (.inr hq))

theorem packageName?_parts (h : packageName? s = some n) : partsOf n = dotParts s.toList := by
  unfold packageName? at h
  split at h
  · rw [← Option.some.inj h, partsOf_nameOf]
  · exact absurd h (by simp)

theorem packageName?_isPackagePart (h : packageName? s = some n) :
    ∀ p ∈ dotParts s.toList, isPackagePart p = true := by
  unfold packageName? at h
  split at h
  · rename_i hall; exact List.all_eq_true.mp hall
  · exact absurd h (by simp)

theorem packageName?_inj (hs : packageName? s = some n) (ht : packageName? t = some n) :
    s = t := by
  apply String.toList_injective
  rw [← dotJoin_dotParts s.toList, ← dotJoin_dotParts t.toList, ← packageName?_parts hs,
    ← packageName?_parts ht]

theorem packageName?_chars (h : packageName? s = some n) {c : Char} (hc : c ∈ s.toList) :
    c = '.' ∨ c.isAlphanum = true ∨ c = '_' ∨ c = '-' ∨ c = '\'' := by
  rcases mem_dotParts hc with hd | ⟨p, hp, hcp⟩
  · exact .inl hd
  · have hpart := packageName?_isPackagePart h p hp
    match p, hpart, hcp with
    | d :: ds, hpart, hcp =>
      simp only [isPackagePart, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hpart
      rcases List.mem_cons.mp hcp with rfl | hcd
      · exact .inr (.inl (by simp [Char.isAlphanum, hpart.1]))
      · rcases hpart.2 c hcd with ((ha | hu) | hh) | hq
        · exact .inr (.inl ha)
        · exact .inr (.inr (.inl hu))
        · exact .inr (.inr (.inr (.inl hh)))
        · exact .inr (.inr (.inr (.inr hq)))

theorem packageName?_of_moduleName? (h : moduleName? s = some n) : packageName? s = some n := by
  have hall : (dotParts s.toList).all isPackagePart = true :=
    List.all_eq_true.mpr fun p hp => isPackagePart_of_isPart (moduleName?_isPart h p hp)
  unfold moduleName? at h
  split at h
  · simp [packageName?, hall, Option.some.inj h]
  · exact absurd h (by simp)

theorem packageIdOf_packageName? (h : packageName? s = some n) : packageIdOf n = s := by
  unfold packageIdOf
  rw [packageName?_parts h, dotJoin_dotParts, String.ofList_toList]

theorem packageId?_eq_some_iff :
    packageId? s = some id ↔ id = s ∧ (dotParts s.toList).all isPackagePart = true := by
  unfold packageId? packageName?
  split
  · rename_i hall
    simp only [Option.map_some, Option.some.injEq, hall, and_true]
    rw [packageIdOf, partsOf_nameOf, dotJoin_dotParts, String.ofList_toList]
    exact eq_comm
  · rename_i hnot
    simp [hnot]

theorem packageId?_inj (hs : packageId? s = some id) (ht : packageId? t = some id) : s = t := by
  have hs' := (packageId?_eq_some_iff.mp hs).1
  have ht' := (packageId?_eq_some_iff.mp ht).1
  exact hs'.symm.trans ht'

theorem packageId?_ne_empty (h : packageId? s = some id) : id ≠ "" := by
  obtain ⟨rfl, hall⟩ := packageId?_eq_some_iff.mp h
  intro hempty
  subst hempty
  simp [dotParts, isPackagePart] at hall

theorem packageId?_chars (h : packageId? s = some id) {c : Char} (hc : c ∈ id.toList) :
    c = '.' ∨ c.isAlphanum = true ∨ c = '_' ∨ c = '-' ∨ c = '\'' := by
  obtain ⟨rfl, hall⟩ := packageId?_eq_some_iff.mp h
  exact packageName?_chars (n := nameOf (dotParts id.toList)) (by simp [packageName?, hall]) hc

end

end LeanIntent.Required
