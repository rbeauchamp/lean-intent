module

public import LeanIntent.Structures
public import LeanIntent.MachineDeclared.Handler

public section

namespace LeanIntent.StructureDeclared

open Lean Elab Command Term Meta

def standsDecl : MetaM Name := asking do
  let info ← getConstInfoInduct ``Structure.Stands
  let some c := info.ctors.find? fun c =>
      (privateToUserName? c).getD c == `LeanIntent.Structure.Stands.decl
    | throwError "LeanIntent.CoveredStructure: `Structure.Stands` has no constructor `decl`"
  return c

@[expose] def refusal? (env : Environment) (_h : Loaded env) (indVal : InductiveVal) :
    Option String :=
  if !isStructure (env.setExporting false) indVal.name then some "it is not a structure"
  else if indVal.isUnsafe then some "it is unsafe"
  else if indVal.numIndices != 0 then some "it is an inductive family with indices"
  else if indVal.ctors.length != 1 then some "it does not have exactly one constructor"
  else if indVal.isRec || indVal.numNested != 0 then some "it is recursive"
  else if indVal.all.length != 1 then some "it is one of a mutual declaration"
  else none

@[expose] def levelGe2 : Level → Bool
  | .succ (.succ _) => true
  | .max l₁ l₂ => levelGe2 l₁ || levelGe2 l₂
  | _ => false

private def isDefEqNoAssign (a b : Expr) : MetaM Bool := asking do
  withNewMCtxDepth <| isDefEq a b

private def applySlot (slot : SlotPath) (e : Expr) : MetaM Expr := asking do
  match slot with
  | .here => return e
  | .fst p => applySlot p (← mkAppM ``Prod.fst #[e])
  | .snd p => applySlot p (← mkAppM ``Prod.snd #[e])
  | .pfst p => applySlot p (← mkAppM ``PProd.fst #[e])
  | .psnd p => applySlot p (← mkAppM ``PProd.snd #[e])

private def wrapSlot (wrap : SlotPath → SlotPath) (xs : List (SlotPath × Expr)) :
    List (SlotPath × Expr) :=
  xs.map fun (p, ty) => (wrap p, ty)

private def splitLeafSlots (fuel : Nat) (e : Expr) : MetaM (List (SlotPath × Expr)) := asking do
  match fuel with
  | 0 => return [(.here, e.cleanupAnnotations)]
  | fuel + 1 =>
    let w ← whnf e
    if let some (a, b) := w.app2? ``Prod then
      let la ← splitLeafSlots fuel a
      let lb ← splitLeafSlots fuel b
      return wrapSlot .fst la ++ wrapSlot .snd lb
    else if let some (a, b) := w.app2? ``PProd then
      let la ← splitLeafSlots fuel a
      let lb ← splitLeafSlots fuel b
      return wrapSlot .pfst la ++ wrapSlot .psnd lb
    else
      return [(.here, e.cleanupAnnotations)]

private def collectSlots (e : Expr) : MetaM (List (SlotPath × Expr)) := asking do
  let w ← whnf e
  if (w.app2? ``Prod).isSome || (w.app2? ``PProd).isSome then
    let leaves ← splitLeafSlots 32 e
    return (.here, e.cleanupAnnotations) :: leaves
  else
    return [(.here, e.cleanupAnnotations)]

private def isTypeSort (e : Expr) : MetaM Bool := asking do
  match ← whnf e with
  | .sort l => return (MachineDeclared.sortKind? l matches some (.type _))
  | _ => return false

private def detectReachable (fs : Array Expr) (plainTypes : Array Nat)
    (nonTypes : Array (Nat × Expr × Bool)) : MetaM (Option ReachableKind) := asking do
  let mut found : Array ReachableKind := #[]
  for sIdx in plainTypes do
    let some sFVar := fs[sIdx]? | continue
    let mut inits : Array Nat := #[]
    for (idx, fTy, _) in nonTypes do
      if ← isDefEqNoAssign fTy sFVar then
        inits := inits.push idx
    let #[initIdx] := inits | continue
    let mut mealyCands : Array (Nat × Bool × Bool) := #[]
    let mut autoMealyCands : Array (Nat × Bool × Bool) := #[]
    let mut mooreStepCands : Array (Nat × Bool) := #[]
    let mut obsCands : Array Nat := #[]
    for (idx, fTy, isFn) in nonTypes do
      if idx == initIdx || !isFn then continue
      let .forallE _ a b _ ← whnf fTy | continue
      unless (← isDefEqNoAssign a sFVar) && !b.hasLooseBVars do continue
      let bW ← whnf b
      match bW with
      | .forallE _ iTy c _ =>
        if c.hasLooseBVars then continue
        unless ← isTypeSort (← inferType iTy) do continue
        let cW ← whnf c
        if ← isDefEqNoAssign cW sFVar then
          mooreStepCands := mooreStepCands.push (idx, true)
        else if let some (x, y) := cW.app2? ``Prod then
          if ← isDefEqNoAssign y sFVar then
            if ← isTypeSort (← inferType x) then
              mealyCands := mealyCands.push (idx, false, false)
          else if ← isDefEqNoAssign x sFVar then
            if ← isTypeSort (← inferType y) then
              mealyCands := mealyCands.push (idx, true, false)
        else if let some (x, y) := cW.app2? ``PProd then
          if ← isDefEqNoAssign y sFVar then
            if ← isTypeSort (← inferType x) then
              mealyCands := mealyCands.push (idx, false, true)
          else if ← isDefEqNoAssign x sFVar then
            if ← isTypeSort (← inferType y) then
              mealyCands := mealyCands.push (idx, true, true)
      | _ =>
        if ← isDefEqNoAssign bW sFVar then
          mooreStepCands := mooreStepCands.push (idx, false)
        else if let some (x, y) := bW.app2? ``Prod then
          if ← isDefEqNoAssign y sFVar then
            if ← isTypeSort (← inferType x) then
              autoMealyCands := autoMealyCands.push (idx, false, false)
          else if ← isDefEqNoAssign x sFVar then
            if ← isTypeSort (← inferType y) then
              autoMealyCands := autoMealyCands.push (idx, true, false)
        else if let some (x, y) := bW.app2? ``PProd then
          if ← isDefEqNoAssign y sFVar then
            if ← isTypeSort (← inferType x) then
              autoMealyCands := autoMealyCands.push (idx, false, true)
          else if ← isDefEqNoAssign x sFVar then
            if ← isTypeSort (← inferType y) then
              autoMealyCands := autoMealyCands.push (idx, true, true)
        else
          if ← isTypeSort (← inferType bW) then
            obsCands := obsCands.push idx
    let totalSteps := mealyCands.size + autoMealyCands.size + mooreStepCands.size
    if totalSteps != 1 then continue
    if let #[(stepIdx, memFirst, isPProd)] := mealyCands then
      if obsCands.isEmpty then
        found := found.push (.opaqueMealy sIdx initIdx stepIdx memFirst isPProd)
    else if let #[(stepIdx, memFirst, isPProd)] := autoMealyCands then
      if obsCands.isEmpty then
        found := found.push (.opaqueAutoMealy sIdx initIdx stepIdx memFirst isPProd)
    else if let #[(stepIdx, hasIn)] := mooreStepCands then
      if let #[obsIdx] := obsCands then
        if hasIn then
          found := found.push (.opaqueMoore sIdx initIdx stepIdx obsIdx)
        else
          found := found.push (.opaqueAutoMoore sIdx initIdx stepIdx obsIdx)
      else if obsCands.isEmpty then
        found := found.push (.pureTransition sIdx initIdx stepIdx hasIn)
  match found with
  | #[rk] => return some rk
  | _ => return none

def readSchema (indVal : InductiveVal) (us : List Level) (as : Array Expr) : MetaM StructSchema :=
    asking do
  let fail {α : Type} (why : String) : MetaM α :=
    throwError "LeanIntent.CoveredStructure: `{.ofConstName indVal.name}` is not covered: {why}"
  let some c := indVal.ctors.head? | fail "it has no constructor"
  let instIndTy ← instantiateForall (indVal.type.instantiateLevelParams indVal.levelParams us) as
  let resSort ← match ← whnf instIndTy with
    | .sort l =>
      match MachineDeclared.sortKind? l with
      | some (.type _) => pure l.normalize
      | _ => fail "it does not live in a `Type` universe"
    | _ => fail "it does not live in a `Type` universe"
  let info ← getConstInfoCtor c
  let type ← instantiateForall (info.type.instantiateLevelParams info.levelParams us) as
  forallTelescope type fun fs _ => do
    if fs.isEmpty then
      fail "it has no fields"
    let mut hasTypeOrFam := false
    let mut plainTypes : Array Nat := #[]
    let mut nonTypes : Array (Nat × Expr × Bool) := #[]
    let mut opSpecs : Array OpFieldSpec := #[]
    for h : idx in [0:fs.size] do
      let f := fs[idx]
      let fTy ← inferType f
      let .sort fSort ← whnf (← inferType fTy)
        | fail s!"field {idx} does not live in a sort"
      match MachineDeclared.sortKind? fSort with
      | some .prop => continue
      | some (.type _) => pure ()
      | none =>
        fail s!"field {idx} lives in a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
      let fTyW ← whnf fTy
      if let .sort l := fTyW then
        match MachineDeclared.sortKind? l with
        | some (.type _) =>
          hasTypeOrFam := true
          plainTypes := plainTypes.push idx
          continue
        | some .prop => pure ()
        | none =>
          fail s!"field {idx} is a carried `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
      let (isFam, opSpec?) ← forallTelescopeReducing fTy fun args ret => do
        if args.isEmpty then
          return (false, none)
        let mut nonPropArgCount := 0
        let mut argIsProp : Array Bool := #[]
        for arg in args do
          let .sort argSort ← whnf (← inferType (← inferType arg))
            | fail s!"field {idx} has an argument whose type does not live in a sort"
          match MachineDeclared.sortKind? argSort with
          | some .prop =>
            argIsProp := argIsProp.push true
          | some (.type _) =>
            argIsProp := argIsProp.push false
            nonPropArgCount := nonPropArgCount + 1
          | none =>
            fail s!"field {idx} takes an argument in a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
        if let .sort l := ← whnf ret then
          match MachineDeclared.sortKind? l with
          | some (.type _) => return (true, none)
          | some .prop => pure ()
          | none =>
            fail s!"field {idx} is a type family returning a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
        let rawSlots ← collectSlots ret
        let mut validSlots : Array (SlotPath × Expr) := #[]
        for (slotPath, slotTy) in rawSlots do
          let .sort slotSort ← whnf (← inferType slotTy)
            | fail s!"field {idx} has a return slot whose type does not live in a sort"
          match MachineDeclared.sortKind? slotSort with
          | some .prop => continue
          | some (.type _) => validSlots := validSlots.push (slotPath, slotTy)
          | none =>
            fail s!"field {idx} returns a value in a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
        if nonPropArgCount == 0 then
          return (false, none)
        let mut slotSpecs : Array OpSlotSpec := #[]
        for (slotPath, slotTy) in validSlots do
          let canConst := !MachineDeclared.namesAny slotTy args
          let mut ignorable : Array Nat := #[]
          let mut returnable : Array Nat := #[]
          for hp : p in [0:args.size] do
            if argIsProp[p]?.getD false then continue
            let arg := args[p]
            let argTy ← inferType arg
            let mut depLater := MachineDeclared.namesAny slotTy #[arg]
            if !depLater then
              for hq : q in [p + 1 : args.size] do
                if MachineDeclared.namesAny (← inferType args[q]) #[arg] then
                  depLater := true
            if !depLater && (nonPropArgCount >= 2 || !canConst) then
              ignorable := ignorable.push p
            if ← isDefEqNoAssign argTy slotTy then
              returnable := returnable.push p
          if canConst || !ignorable.isEmpty || !returnable.isEmpty then
            slotSpecs := slotSpecs.push {
              slot := slotPath
              canConst
              ignorableArgs := ignorable.toList
              returnableArgs := returnable.toList
            }
        if slotSpecs.isEmpty then
          return (false, none)
        return (false, some { fieldIdx := idx, arity := args.size, slots := slotSpecs.toList })
      if isFam then
        hasTypeOrFam := true
      else
        let isFn := fTyW.isForall
        nonTypes := nonTypes.push (idx, fTy.cleanupAnnotations, isFn)
        if let some sp := opSpec? then
          opSpecs := opSpecs.push sp
    unless hasTypeOrFam || levelGe2 resSort do
      fail "it is not a higher-universe structure (use `deriving LeanIntent.HasCode` for `Type` structures)"
    let reachable ← detectReachable fs plainTypes nonTypes
    let schema : StructSchema := { ops := opSpecs.toList, reachable }
    if schema.checks.isEmpty then
      fail "none of its operations admits a closed degeneracy check without fixing a carried type"
    return schema

@[expose] def toNatListExpr : List Nat → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  | n :: ns =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (mkNatLit n) (toNatListExpr ns)

@[expose] def toSlotPathExpr : SlotPath → Expr
  | .here => mkConst ``SlotPath.here
  | .fst p => mkApp (mkConst ``SlotPath.fst) (toSlotPathExpr p)
  | .snd p => mkApp (mkConst ``SlotPath.snd) (toSlotPathExpr p)
  | .pfst p => mkApp (mkConst ``SlotPath.pfst) (toSlotPathExpr p)
  | .psnd p => mkApp (mkConst ``SlotPath.psnd) (toSlotPathExpr p)

@[expose] def toOpSlotExpr (s : OpSlotSpec) : Expr :=
  mkApp4 (mkConst ``OpSlotSpec.mk) (toSlotPathExpr s.slot) (toExpr s.canConst)
    (toNatListExpr s.ignorableArgs) (toNatListExpr s.returnableArgs)

@[expose] def toOpSlotListExpr : List OpSlotSpec → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``OpSlotSpec)
  | s :: ss =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``OpSlotSpec)
      (toOpSlotExpr s) (toOpSlotListExpr ss)

@[expose] def toOpFieldExpr (op : OpFieldSpec) : Expr :=
  mkApp3 (mkConst ``OpFieldSpec.mk) (mkNatLit op.fieldIdx) (mkNatLit op.arity)
    (toOpSlotListExpr op.slots)

@[expose] def toOpFieldListExpr : List OpFieldSpec → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``OpFieldSpec)
  | o :: os =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``OpFieldSpec)
      (toOpFieldExpr o) (toOpFieldListExpr os)

@[expose] def toReachableExpr : ReachableKind → Expr
  | .opaqueMealy m i s mf ip =>
    mkApp5 (mkConst ``ReachableKind.opaqueMealy)
      (mkNatLit m) (mkNatLit i) (mkNatLit s) (toExpr mf) (toExpr ip)
  | .opaqueMoore s i st o =>
    mkApp4 (mkConst ``ReachableKind.opaqueMoore)
      (mkNatLit s) (mkNatLit i) (mkNatLit st) (mkNatLit o)
  | .opaqueAutoMealy m i s mf ip =>
    mkApp5 (mkConst ``ReachableKind.opaqueAutoMealy)
      (mkNatLit m) (mkNatLit i) (mkNatLit s) (toExpr mf) (toExpr ip)
  | .opaqueAutoMoore s i st o =>
    mkApp4 (mkConst ``ReachableKind.opaqueAutoMoore)
      (mkNatLit s) (mkNatLit i) (mkNatLit st) (mkNatLit o)
  | .pureTransition s i st hi =>
    mkApp4 (mkConst ``ReachableKind.pureTransition)
      (mkNatLit s) (mkNatLit i) (mkNatLit st) (toExpr hi)

@[expose] def toSchemaExpr (schema : StructSchema) : Expr :=
  let reachE := match schema.reachable with
    | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``ReachableKind)
    | some rk => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``ReachableKind)
        (toReachableExpr rk)
  mkApp2 (mkConst ``StructSchema.mk) (toOpFieldListExpr schema.ops) reachE

@[expose] def toCheckExpr : StructCheck → Expr
  | .constOp f s => mkApp2 (mkConst ``StructCheck.constOp) (mkNatLit f) (toSlotPathExpr s)
  | .ignoresArg f s a =>
    mkApp3 (mkConst ``StructCheck.ignoresArg) (mkNatLit f) (toSlotPathExpr s) (mkNatLit a)
  | .returnsArg f s a =>
    mkApp3 (mkConst ``StructCheck.returnsArg) (mkNatLit f) (toSlotPathExpr s) (mkNatLit a)
  | .reachableConst => mkConst ``StructCheck.reachableConst
  | .reachableFixedInAdvance => mkConst ``StructCheck.reachableFixedInAdvance
  | .reachableHistoryBlind => mkConst ``StructCheck.reachableHistoryBlind
  | .reachableInputBlind => mkConst ``StructCheck.reachableInputBlind
  | .reachableIdle => mkConst ``StructCheck.reachableIdle

@[expose] def toCheckListExpr : List StructCheck → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``StructCheck)
  | c :: cs =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``StructCheck)
      (toCheckExpr c) (toCheckListExpr cs)

private def getField (fieldVals : Array Expr) (idx : Nat) : MetaM Expr := asking do
  let some v := fieldVals[idx]?
    | throwError "LeanIntent.CoveredStructure: field index {idx} out of bounds"
  return v

private def extractStepInput (step : Expr) : MetaM Expr := asking do
  let .forallE _ _ b _ ← whnf (← inferType step)
    | throwError "LeanIntent.CoveredStructure: step field is not a function"
  let .forallE _ inTy _ _ ← whnf b
    | throwError "LeanIntent.CoveredStructure: step field does not take an input"
  return inTy.cleanupAnnotations

private def pairProj (isPProd first : Bool) (e : Expr) : MetaM Expr := asking do
  if isPProd then
    if first then mkAppM ``PProd.fst #[e] else mkAppM ``PProd.snd #[e]
  else
    if first then mkAppM ``Prod.fst #[e] else mkAppM ``Prod.snd #[e]

def buildCheckProp (schema : StructSchema) (chk : StructCheck) (fieldVals : Array Expr) :
    MetaM Expr := asking do
  match chk with
  | .constOp fieldIdx slot =>
    let some opSpec := schema.ops.find? (·.fieldIdx == fieldIdx)
      | throwError "LeanIntent.CoveredStructure: unknown operation field {fieldIdx}"
    let op ← getField fieldVals fieldIdx
    let opTy ← inferType op
    forallBoundedTelescope opTy opSpec.arity fun xs _ =>
      forallBoundedTelescope opTy opSpec.arity fun ys _ => do
        let lhs ← applySlot slot (mkAppN op xs)
        let rhs ← applySlot slot (mkAppN op ys)
        mkForallFVars (xs ++ ys) (← mkEq lhs rhs)
  | .ignoresArg fieldIdx slot argIdx =>
    let some opSpec := schema.ops.find? (·.fieldIdx == fieldIdx)
      | throwError "LeanIntent.CoveredStructure: unknown operation field {fieldIdx}"
    let op ← getField fieldVals fieldIdx
    let opTy ← inferType op
    forallBoundedTelescope opTy opSpec.arity fun xs _ => do
      if hlt : argIdx < xs.size then
        let argTy ← inferType xs[argIdx]
        withLocalDeclD `y argTy fun y => do
          let ys := xs.set argIdx y hlt
          let lhs ← applySlot slot (mkAppN op xs)
          let rhs ← applySlot slot (mkAppN op ys)
          mkForallFVars (xs.push y) (← mkEq lhs rhs)
      else
        throwError "LeanIntent.CoveredStructure: argument index {argIdx} out of bounds"
  | .returnsArg fieldIdx slot argIdx =>
    let some opSpec := schema.ops.find? (·.fieldIdx == fieldIdx)
      | throwError "LeanIntent.CoveredStructure: unknown operation field {fieldIdx}"
    let op ← getField fieldVals fieldIdx
    let opTy ← inferType op
    forallBoundedTelescope opTy opSpec.arity fun xs _ => do
      if hlt : argIdx < xs.size then
        let lhs ← applySlot slot (mkAppN op xs)
        mkForallFVars xs (← mkEq lhs xs[argIdx])
      else
        throwError "LeanIntent.CoveredStructure: argument index {argIdx} out of bounds"
  | .reachableConst | .reachableFixedInAdvance | .reachableHistoryBlind
  | .reachableInputBlind | .reachableIdle =>
    let some rk := schema.reachable
      | throwError "LeanIntent.CoveredStructure: reachable check without reachable core"
    match rk with
    | .opaqueMealy memIdx initIdx stepIdx memFirst isPProd =>
      let M ← getField fieldVals memIdx
      let init ← getField fieldVals initIdx
      let step ← getField fieldVals stepIdx
      let I ← extractStepInput step
      let listI ← mkAppM ``List #[I]
      let stepNext ← withLocalDeclD `s M fun s =>
        withLocalDeclD `i I fun i => do
          mkLambdaFVars #[s, i] (← pairProj isPProd memFirst (mkApp2 step s i))
      let stepOut ← withLocalDeclD `s M fun s =>
        withLocalDeclD `i I fun i => do
          mkLambdaFVars #[s, i] (← pairProj isPProd (!memFirst) (mkApp2 step s i))
      let memAfter (h : Expr) : MetaM Expr := mkAppM ``List.foldl #[stepNext, init, h]
      let beh (h i : Expr) : MetaM Expr := return mkApp2 stepOut (← memAfter h) i
      match chk with
      | .reachableConst =>
        withLocalDeclD `h₁ listI fun h₁ =>
          withLocalDeclD `i₁ I fun i₁ =>
            withLocalDeclD `h₂ listI fun h₂ =>
              withLocalDeclD `i₂ I fun i₂ => do
                mkForallFVars #[h₁, i₁, h₂, i₂] (← mkEq (← beh h₁ i₁) (← beh h₂ i₂))
      | .reachableFixedInAdvance =>
        withLocalDeclD `h₁ listI fun h₁ =>
          withLocalDeclD `i₁ I fun i₁ =>
            withLocalDeclD `h₂ listI fun h₂ =>
              withLocalDeclD `i₂ I fun i₂ => do
                let lenEq ← mkEq (← mkAppM ``List.length #[h₁]) (← mkAppM ``List.length #[h₂])
                withLocalDeclD `hl lenEq fun hl => do
                  mkForallFVars #[h₁, i₁, h₂, i₂, hl] (← mkEq (← beh h₁ i₁) (← beh h₂ i₂))
      | .reachableHistoryBlind =>
        withLocalDeclD `h₁ listI fun h₁ =>
          withLocalDeclD `h₂ listI fun h₂ =>
            withLocalDeclD `i I fun i => do
              mkForallFVars #[h₁, h₂, i] (← mkEq (← beh h₁ i) (← beh h₂ i))
      | .reachableInputBlind =>
        withLocalDeclD `h listI fun h =>
          withLocalDeclD `i₁ I fun i₁ =>
            withLocalDeclD `i₂ I fun i₂ => do
              mkForallFVars #[h, i₁, i₂] (← mkEq (← beh h i₁) (← beh h i₂))
      | .reachableIdle =>
        withLocalDeclD `h listI fun h => do
          mkForallFVars #[h] (← mkEq (← memAfter h) init)
      | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check"
    | .opaqueMoore _ initIdx stepIdx obsIdx =>
      let init ← getField fieldVals initIdx
      let step ← getField fieldVals stepIdx
      let obs ← getField fieldVals obsIdx
      let I ← extractStepInput step
      let listI ← mkAppM ``List #[I]
      let stateAfter (h : Expr) : MetaM Expr := mkAppM ``List.foldl #[step, init, h]
      let beh (h : Expr) : MetaM Expr := return mkApp obs (← stateAfter h)
      match chk with
      | .reachableConst =>
        withLocalDeclD `h₁ listI fun h₁ =>
          withLocalDeclD `h₂ listI fun h₂ => do
            mkForallFVars #[h₁, h₂] (← mkEq (← beh h₁) (← beh h₂))
      | .reachableFixedInAdvance =>
        withLocalDeclD `h₁ listI fun h₁ =>
          withLocalDeclD `h₂ listI fun h₂ => do
            let lenEq ← mkEq (← mkAppM ``List.length #[h₁]) (← mkAppM ``List.length #[h₂])
            withLocalDeclD `hl lenEq fun hl => do
              mkForallFVars #[h₁, h₂, hl] (← mkEq (← beh h₁) (← beh h₂))
      | .reachableIdle =>
        withLocalDeclD `h listI fun h => do
          mkForallFVars #[h] (← mkEq (← stateAfter h) init)
      | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check for opaqueMoore"
    | .opaqueAutoMealy memIdx initIdx stepIdx memFirst isPProd =>
      let M ← getField fieldVals memIdx
      let init ← getField fieldVals initIdx
      let step ← getField fieldVals stepIdx
      let stepNext ← withLocalDeclD `s M fun s => do
        mkLambdaFVars #[s] (← pairProj isPProd memFirst (mkApp step s))
      let stepOut ← withLocalDeclD `s M fun s => do
        mkLambdaFVars #[s] (← pairProj isPProd (!memFirst) (mkApp step s))
      let memAfter (n : Expr) : MetaM Expr := mkAppM ``Nat.repeat #[stepNext, n, init]
      let beh (n : Expr) : MetaM Expr := return mkApp stepOut (← memAfter n)
      match chk with
      | .reachableConst =>
        withLocalDeclD `n₁ (mkConst ``Nat) fun n₁ =>
          withLocalDeclD `n₂ (mkConst ``Nat) fun n₂ => do
            mkForallFVars #[n₁, n₂] (← mkEq (← beh n₁) (← beh n₂))
      | .reachableIdle =>
        withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkForallFVars #[n] (← mkEq (← memAfter n) init)
      | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check for opaqueAutoMealy"
    | .opaqueAutoMoore _ initIdx stepIdx obsIdx =>
      let init ← getField fieldVals initIdx
      let step ← getField fieldVals stepIdx
      let obs ← getField fieldVals obsIdx
      let stateAfter (n : Expr) : MetaM Expr := mkAppM ``Nat.repeat #[step, n, init]
      let beh (n : Expr) : MetaM Expr := return mkApp obs (← stateAfter n)
      match chk with
      | .reachableConst =>
        withLocalDeclD `n₁ (mkConst ``Nat) fun n₁ =>
          withLocalDeclD `n₂ (mkConst ``Nat) fun n₂ => do
            mkForallFVars #[n₁, n₂] (← mkEq (← beh n₁) (← beh n₂))
      | .reachableIdle =>
        withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkForallFVars #[n] (← mkEq (← stateAfter n) init)
      | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check for opaqueAutoMoore"
    | .pureTransition _ initIdx stepIdx hasInput =>
      let init ← getField fieldVals initIdx
      let step ← getField fieldVals stepIdx
      if hasInput then
        let I ← extractStepInput step
        let listI ← mkAppM ``List #[I]
        let stateAfter (h : Expr) : MetaM Expr := mkAppM ``List.foldl #[step, init, h]
        match chk with
        | .reachableFixedInAdvance =>
          withLocalDeclD `h₁ listI fun h₁ =>
            withLocalDeclD `h₂ listI fun h₂ => do
              let lenEq ← mkEq (← mkAppM ``List.length #[h₁]) (← mkAppM ``List.length #[h₂])
              withLocalDeclD `hl lenEq fun hl => do
                mkForallFVars #[h₁, h₂, hl] (← mkEq (← stateAfter h₁) (← stateAfter h₂))
        | .reachableIdle =>
          withLocalDeclD `h listI fun h => do
            mkForallFVars #[h] (← mkEq (← stateAfter h) init)
        | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check for pureTransition"
      else
        let stateAfter (n : Expr) : MetaM Expr := mkAppM ``Nat.repeat #[step, n, init]
        match chk with
        | .reachableIdle =>
          withLocalDeclD `n (mkConst ``Nat) fun n => do
            mkForallFVars #[n] (← mkEq (← stateAfter n) init)
        | _ => throwError "LeanIntent.CoveredStructure: unexpected reachable check for pureTransition"

def checkAttestation (ctor : Name) (ci : ConstantInfo) : MetaM (Option String × Option String) :=
    askingIn fun env loaded => do
  let .thmInfo v := ci | return (none, some "it is not a theorem")
  if (Cone.exprRefs v.type []).contains ctor then
    return (none, some "its statement names the constructor")
  unless (Cone.exprRefs v.value []).count ctor == 1 do
    return (none, some "its value does not name the constructor exactly once")
  lambdaTelescope v.value fun _ body => do
    unless body.isAppOfArity ctor 3 do
      return (none, some "its value is not one application of the constructor under `fun` binders")
    let .app (.app (.app _ α) schemaExpr) holdsExpr := body
      | return (none, some "its value is not one application of the constructor under `fun` binders")
    let ty := toString (← ppExpr α)
    let fail (why : String) : MetaM (Option String × Option String) := return (some ty, some why)
    let α' ← whnf α
    let .const T us := α'.getAppFn | fail "the type is not a structure applied to its parameters"
    let some (.inductInfo indVal) := env.find? T
      | fail "the type is not a structure applied to its parameters"
    if let some why := refusal? env loaded indVal then
      return ← fail s!"the handler does not cover `{T}`: {why}"
    unless us.length == indVal.levelParams.length do
      return ← fail "the type's universe levels do not match its declaration"
    unless us.all fun u => (MachineDeclared.levelParamNames u).all fun p =>
        v.levelParams.contains p do
      return ← fail "the type names a universe parameter not declared by the attestation"
    let as := α'.getAppArgs
    unless as.size == indVal.numParams do
      return ← fail "the type is not a structure applied to its parameters"
    let some ctorName := indVal.ctors.head?
      | return ← fail s!"the handler does not cover `{T}`: it has no constructor"
    let expectedSchema ← try readSchema indVal us as
      catch ex => return ← fail (← ex.toMessageData.toString)
    let kernelEq (a b : Expr) : MetaM Bool := do
      return Kernel.isDefEq (← getEnv) (← getLCtx) a b matches .ok true
    unless ← kernelEq α (mkAppN (mkConst T us) as) do
      return ← fail "Lean's kernel does not find the type to be its declaration applied to its parameters"
    unless ← kernelEq schemaExpr (toSchemaExpr expectedSchema) do
      return ← fail "Lean's kernel does not find its schema to be the one the declaration fixes"
    let ctorInfo ← getConstInfoCtor ctorName
    let ctorType ← instantiateForall (ctorInfo.type.instantiateLevelParams ctorInfo.levelParams us) as
    let bad? ← forallTelescope ctorType fun fs _ => do
      let ctorVal := mkAppN (mkConst ctorName us) (as ++ fs)
      for chk in expectedSchema.checks do
        let expected ← try buildCheckProp expectedSchema chk fs
          catch ex => return some (← ex.toMessageData.toString)
        let lhs := mkApp2 holdsExpr (toCheckExpr chk) ctorVal
        unless ← kernelEq lhs expected do
          return some s!"its predicate does not match the declaration's check on `{ctorName}` applied to its fields"
      return none
    if let some why := bad? then
      return ← fail why
    return (some ty, none)

def mkCoveredStructure (declName : Name) : CommandElabM Unit := askingIn fun env loaded => do
  let indVal ← getConstInfoInduct declName
  if let some why := refusal? env loaded indVal then
    throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` is not covered: {why}"
  let instName := (← getCurrNamespace) ++
    (← liftTermElabM <| Deriving.mkInstName ``CoveredStructure declName)
  let act ← Declared.writtenName
  let holdsName := act (instName ++ `holds)
  let standsName := act (instName ++ `stands)
  let instName' := act instName
  let ctor ← liftTermElabM standsDecl
  liftTermElabM do
    let keptParams := indVal.levelParams
    let keptUs := keptParams.map Level.param
    let us := keptUs
    let type := indVal.type.instantiateLevelParams indVal.levelParams us
    forallBoundedTelescope type indVal.numParams fun xs body => do
      withNewBinderInfos (xs.filterMap fun x => x.fvarId?.map (·, .implicit)) do
        let wLevel ← match ← whnf body with
          | .sort l =>
            match MachineDeclared.sortKind? l with
            | some (.type w) => pure w
            | _ =>
              throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` is not covered: it does not live in a `Type` universe"
          | _ =>
            throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` is not covered: it does not live in a `Type` universe"
        let W := mkAppN (mkConst declName us) xs
        if (← synthInstance? (mkApp (mkConst ``CoveredStructure [wLevel]) W)).isSome then
          throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` is already covered by `CoveredStructure`"
        let schema ← readSchema indVal us xs
        let c0 :: cs := schema.checks
          | throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` has no checks"
        let some ctorName := indVal.ctors.head?
          | throwError "LeanIntent.CoveredStructure: `{.ofConstName declName}` has no constructor"
        let ctorInfo ← getConstInfoCtor ctorName
        let ctorType ← instantiateForall
          (ctorInfo.type.instantiateLevelParams ctorInfo.levelParams us) xs
        withLocalDeclD `c (mkConst ``StructCheck) fun cVar =>
          withLocalDeclD `w W fun w => do
            let numFields ← forallTelescope ctorType fun fs _ => pure fs.size
            let mut subProjs : Array Expr := #[]
            for idx in [0:numFields] do
              let (ty, isPropField) ← forallTelescope ctorType fun fs _ => do
                let fTy ← inferType (fs[idx]?.getD (mkConst ``Unit))
                let fSort ← whnf (← inferType fTy)
                let fids := fs.extract 0 idx
                let mut cur := fTy
                for j in [0:fids.size] do
                  if let (some fid, some rep) := (fids[j]?, subProjs[j]?) then
                    cur := cur.replaceFVar fid rep
                let isProp := match fSort with
                  | .sort l => l.normalize == Level.zero
                  | _ => false
                return (cur, isProp)
              let pName := act (instName ++ Name.mkSimple s!"field{idx}")
              Declared.addFunLevels pName keptParams (xs.push w) ty
                (Expr.proj declName idx w) isPropField
              subProjs := subProjs.push (mkAppN (mkConst pName keptUs) (xs.push w))
            let motive := Expr.lam `b (mkConst ``Bool) (mkSort Level.zero) .default
            let mut bodyExpr := Lean.mkConst ``False
            for chk in schema.checks.reverse do
              let prop ← buildCheckProp schema chk subProjs
              let cond := mkApp2 (mkConst ``StructCheck.beq) cVar (toCheckExpr chk)
              bodyExpr := mkApp4 (mkConst ``Bool.rec [Level.one]) motive bodyExpr prop cond
            Declared.addFunLevels holdsName keptParams (xs ++ #[cVar, w]) (mkSort Level.zero)
              bodyExpr false
        let schemaE := toSchemaExpr schema
        let holdsApp := mkAppN (mkConst holdsName keptUs) xs
        let neNilProof := mkApp3 (mkConst ``List.cons_ne_nil [Level.zero])
          (mkConst ``StructCheck) (toCheckExpr c0) (toCheckListExpr cs)
        Declared.addFunLevels standsName keptParams xs
          (mkApp3 (mkConst ``Structure.Stands [wLevel]) W schemaE holdsApp)
          (mkApp3 (mkConst ctor [wLevel]) W schemaE holdsApp) true
        Declared.addFunLevels instName' keptParams xs
          (mkApp (mkConst ``CoveredStructure [wLevel]) W)
          (mkAppN (mkConst ``CoveredStructure.mk [wLevel])
            #[W, schemaE, holdsApp, neNilProof, mkAppN (mkConst standsName keptUs) xs]) false
        addInstance instName' .global (prio := 1000)
  let (_, why?) ← liftTermElabM <| withoutExporting do
    checkAttestation ctor (← getConstInfo standsName)
  if let some why := why? then
    throwError "LeanIntent.CoveredStructure: the coverage written for `{.ofConstName declName}` fails the audit of declared types' codes: {why}"

def handler (declNames : Array Name) : CommandElabM Bool := asking do
  unless ← declNames.allM isInductive do
    return false
  if (← getEnv).header.isModule && declNames.any isPrivateName then
    let pub := declNames.toList.filter (!isPrivateName ·)
    unless pub.isEmpty do
      throwError "LeanIntent.CoveredStructure: {MessageData.andList (pub.map fun n => m!"`{.ofConstName n}`")} cannot be derived by this command: the command also derives a structure that is not public, so Lean would make every coverage it writes private; derive the public structures in a command of their own"
  let hidden := (← getEnv).header.isModule && !(← getScope).isPublic
  withScope (fun sc => { sc with
    isNoncomputable := sc.isNoncomputable || hidden
    varDecls := #[]
    varUIds := #[]
    includedVars := []
    omittedVars := []
    levelNames := [] }) do
    for n in declNames do
      mkCoveredStructure n
  return true

end LeanIntent.StructureDeclared
