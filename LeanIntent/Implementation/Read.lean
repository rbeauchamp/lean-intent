module

public import Lean
public import LeanIntent.Implementation
public import LeanIntent.Confirmation.Read
public import LeanIntent.Loaded

public section

namespace LeanIntent.Implementation.Read

open Lean Meta LeanIntent.Render LeanIntent.Confirmation.Read

def moduleOf (c : Name) : MetaM Name := asking do
  let env ← getEnv
  match env.getModuleIdxFor? c with
  | some idx =>
    match Confirmation.Read.moduleName? env.header idx.toNat with
    | some m => return m
    | none => throwError "the environment records no module of index {idx.toNat}, which declares {c}"
  | none =>
    unless env.contains c do throwError "unknown constant {c}"
    return env.mainModule

@[expose] def constOf? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .const c _ => some c
  | _ => none

inductive Kind where
  | direct (deliverable : Expr)
  | via (deliverable view : Expr)

@[expose] def Kind.deliverable : Kind → Expr
  | .direct d => d
  | .via d _ => d

@[expose] def isImplHead (head : Name) : Bool :=
  head == ``Implementation || head == ``ImplementationVia

@[expose] def appHead? : Expr → Option Name
  | .app f _ => appHead? f
  | .const c _ => some c
  | _ => none

@[expose] def kindOf? : Expr → Option Kind
  | .app (.app (.const ``Implementation _) _) d => some (.direct d)
  | .app (.app (.app (.app (.const ``ImplementationVia _) _) _) d) view => some (.via d view)
  | _ => none

theorem isImplHead_iff (head : Name) :
    isImplHead head = true ↔ head = ``Implementation ∨ head = ``ImplementationVia := by
  simp [isImplHead]

theorem kindOf?_eq_direct_iff (t d : Expr) :
    kindOf? t = some (.direct d) ↔ ∃ us W, t = .app (.app (.const ``Implementation us) W) d := by
  constructor
  · intro h
    cases t with
    | app f a =>
      cases f with
      | app g w =>
        cases g with
        | const c us =>
          by_cases hc : c = ``Implementation
          · subst hc
            simp only [kindOf?, Option.some.injEq, Kind.direct.injEq] at h
            subst h
            exact ⟨us, w, rfl⟩
          · simp [kindOf?, hc] at h
        | app g1 g2 =>
          cases g1 with
          | app g3 g4 =>
            cases g3 with
            | const c us =>
              by_cases hc : c = ``ImplementationVia <;> simp [kindOf?, hc] at h
            | _ => simp [kindOf?] at h
          | _ => simp [kindOf?] at h
        | _ => simp [kindOf?] at h
      | _ => simp [kindOf?] at h
    | _ => simp [kindOf?] at h
  · rintro ⟨us, W, rfl⟩
    rfl

theorem kindOf?_eq_via_iff (t d view : Expr) :
    kindOf? t = some (.via d view) ↔
      ∃ us W A, t = .app (.app (.app (.app (.const ``ImplementationVia us) W) A) d) view := by
  constructor
  · intro h
    cases t with
    | app f v =>
      cases f with
      | app g a =>
        cases g with
        | const c us =>
          by_cases hc : c = ``Implementation <;> simp [kindOf?, hc] at h
        | app g1 g2 =>
          cases g1 with
          | app g3 g4 =>
            cases g3 with
            | const c us =>
              by_cases hc : c = ``ImplementationVia
              · subst hc
                simp only [kindOf?, Option.some.injEq, Kind.via.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨us, g4, g2, rfl⟩
              · simp [kindOf?, hc] at h
            | _ => simp [kindOf?] at h
          | _ => simp [kindOf?] at h
        | _ => simp [kindOf?] at h
      | _ => simp [kindOf?] at h
    | _ => simp [kindOf?] at h
  · rintro ⟨us, W, A, rfl⟩
    rfl

theorem kindOf?_isSome_appHead {t : Expr} {k : Kind} (h : kindOf? t = some k) :
    ∃ head, appHead? t = some head ∧ isImplHead head = true := by
  cases k with
  | direct d =>
    obtain ⟨us, W, rfl⟩ := (kindOf?_eq_direct_iff t d).mp h
    exact ⟨``Implementation, rfl, by simp [isImplHead]⟩
  | via d view =>
    obtain ⟨us, W, A, rfl⟩ := (kindOf?_eq_via_iff t d view).mp h
    exact ⟨``ImplementationVia, rfl, by simp [isImplHead]⟩

theorem matchesImplHead_of_kindOf? {t : Expr} {k : Kind} (h : kindOf? t = some k) :
    (appHead? t).any isImplHead = true := by
  obtain ⟨head, hhead, himpl⟩ := kindOf?_isSome_appHead h
  simp [hhead, himpl]

def entryOf (decl : Name) : MetaM Entry := asking do
  let t ← readWhnf (← getConstInfo decl).type
  match kindOf? t with
  | some (.direct d) =>
    let args ← ctorArgs (← Confirmation.Read.constOf decl) ``Implementation.mk 4
    let subject ← match constOf? args[2] with
      | some c => pure (some ⟨← moduleOf c, c⟩)
      | none => pure none
    return ⟨decl, constOf? d, subject⟩
  | some (.via d _) =>
    let args ← ctorArgs (← Confirmation.Read.constOf decl) ``ImplementationVia.mk 6
    let subject ← match constOf? args[4] with
      | some c => pure (some ⟨← moduleOf c, c⟩)
      | none => pure none
    return ⟨decl, constOf? d, subject⟩
  | none =>
    throwError
      "the type of {decl} is not `LeanIntent.Implementation` or `LeanIntent.ImplementationVia` \
        applied to a deliverable"

def awaitingEntryOf (decl : Name) : MetaM AwaitingEntry := asking do
  let t ← readWhnf (← getConstInfo decl).type
  let .app (.app (.const ``AwaitingImplementation _) _) d := t
    | throwError
        "the type of {decl} is not `LeanIntent.AwaitingImplementation` applied to a deliverable"
  let args ← ctorArgs (← Confirmation.Read.constOf decl) ``AwaitingImplementation.mk 4
  let reason ← try strLit args[2] catch e =>
    throwError "the reason {decl} gives is not read as a string literal: {e.toMessageData}"
  return ⟨decl, constOf? d, reason⟩

def check (mods : Array Name) : MetaM Report := asking do
  let ds ← declaredIn mods ``Deliverable
  let vs ← (← declaredWhere mods fun t => pure ((appHead? t).any isImplHead)).mapM entryOf
  let as ← (← declaredIn mods ``AwaitingImplementation).mapM awaitingEntryOf
  return report ds.toList vs.toList as.toList

end LeanIntent.Implementation.Read
