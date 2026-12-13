module

public import LeanIntent.Behaviours
public import LeanIntent.MachineDeclared.Handler

public section

namespace LeanIntent.BehaviourDeclared

open Lean Elab Command Term Meta

inductive ProdStep where
  | fst
  | snd
  | pfst
  | psnd

inductive StateForm where
  | plain (stateIdxs : Array Nat) (initIdxs : Array Nat)
  | keyed (famIdx : Nat) (keyTy : Expr) (initIdx : Nat)
  | phased (famIdx : Nat) (initIdx : Nat)

inductive TransForm where
  | mealy (stepIdx : Nat) (stateArgPos : Array Nat) (inArgPos : Nat)
      (inTy : Expr) (outTy : Expr) (outPath : List ProdStep)
      (nextStatePaths : Array (List ProdStep))
  | moore (stepIdx : Nat) (stateArgPos : Array Nat) (inArgPos : Nat)
      (inTy : Expr) (nextStatePaths : Array (List ProdStep))
      (obsFields : Array (Nat × Array Nat × Expr))
  | autoMealy (stepIdx : Nat) (stateArgPos : Array Nat)
      (outTy : Expr) (outPath : List ProdStep)
      (nextStatePaths : Array (List ProdStep))
  | autoMoore (stepIdx : Nat) (stateArgPos : Array Nat)
      (nextStatePaths : Array (List ProdStep))
      (obsFields : Array (Nat × Array Nat × Expr))

structure BehaviourSpec where
  stateForm : StateForm
  transForm : TransForm
  inTy? : Option Expr
  outTy : Expr
  inSort? : Option Level
  outSorts : Array Level

def standsDecl : MetaM Name := asking do
  let info ← getConstInfoInduct ``Behaviour.Stands
  let some c := info.ctors.find? fun c =>
      (privateToUserName? c).getD c == `LeanIntent.Behaviour.Stands.decl
    | throwError "LeanIntent.CoveredBehaviour: `Behaviour.Stands` has no constructor `decl`"
  return c

@[expose] def builtinTypes : List Name :=
  [``HigherMachine, ``MooreMachine, ``AutoMachine, ``AutoMooreMachine,
   ``PhasedMachine, ``PhasedMooreMachine, ``PhasedAutoMachine, ``PhasedAutoMooreMachine]

@[expose] def refusal? (env : Environment) (_h : Loaded env) (indVal : InductiveVal) :
    Option String :=
  if !isStructure (env.setExporting false) indVal.name then some "it is not a structure"
  else if indVal.isUnsafe then some "it is unsafe"
  else if indVal.numIndices != 0 then some "it is an inductive family with indices"
  else if indVal.ctors.length != 1 then some "it does not have exactly one constructor"
  else if indVal.isRec || indVal.numNested != 0 then some "it is recursive"
  else if indVal.all.length != 1 then some "it is one of a mutual declaration"
  else none

private def isDefEqNoAssign (a b : Expr) : MetaM Bool := asking do
  withNewMCtxDepth <| isDefEq a b

private def applyProdPath (path : List ProdStep) (e : Expr) : MetaM Expr := asking do
  let mut cur := e
  for step in path do
    cur ← match step with
      | .fst => mkAppM ``Prod.fst #[cur]
      | .snd => mkAppM ``Prod.snd #[cur]
      | .pfst => mkAppM ``PProd.fst #[cur]
      | .psnd => mkAppM ``PProd.snd #[cur]
  return cur

private def splitProds (fuel : Nat) (stateFVars : Array Expr) (e : Expr) (path : List ProdStep) :
    MetaM (List (List ProdStep × Expr)) := asking do
  match fuel with
  | 0 => return [(path, e.cleanupAnnotations)]
  | fuel + 1 =>
    if !MachineDeclared.namesAny e stateFVars then
      return [(path, e.cleanupAnnotations)]
    let w ← whnf e
    if let some (a, b) := w.app2? ``Prod then
      let la ← splitProds fuel stateFVars a (path ++ [.fst])
      let lb ← splitProds fuel stateFVars b (path ++ [.snd])
      return la ++ lb
    else if let some (a, b) := w.app2? ``PProd then
      let la ← splitProds fuel stateFVars a (path ++ [.pfst])
      let lb ← splitProds fuel stateFVars b (path ++ [.psnd])
      return la ++ lb
    else
      return [(path, e.cleanupAnnotations)]

private def packTypes (tys : List Expr) : MetaM Expr := asking do
  match tys with
  | [] => return mkConst ``Unit
  | [t] => return t
  | t :: ts =>
    let rest ← packTypes ts
    mkAppM ``Prod #[t, rest]

private def packVals (vals : List Expr) : MetaM Expr := asking do
  match vals with
  | [] => return mkConst ``Unit.unit
  | [v] => return v
  | v :: vs =>
    let rest ← packVals vs
    mkAppM ``Prod.mk #[v, rest]

private def unpackVal (k : Nat) (s : Expr) : MetaM (Array Expr) := asking do
  if k == 0 then return #[]
  if k == 1 then return #[s]
  let mut out : Array Expr := #[]
  let mut cur := s
  for i in [0:k] do
    if i + 1 == k then
      out := out.push cur
    else
      out := out.push (← mkAppM ``Prod.fst #[cur])
      cur ← mkAppM ``Prod.snd #[cur]
  return out

private def matchArgsPlain (stateTys : Array Expr) (argTys : Array Expr) :
    MetaM (Option (Array Nat × Option (Nat × Expr))) := asking do
  let k := stateTys.size
  let mut statePos : Array (Option Nat) := Array.replicate k none
  let mut inArg? : Option (Nat × Expr) := none
  for h : pos in [0:argTys.size] do
    let a := argTys[pos]
    let mut matched : Option Nat := none
    for hj : j in [0:k] do
      if ← isDefEqNoAssign a stateTys[j] then
        if matched.isSome then return none
        matched := some j
    match matched with
    | some j =>
      if hlt : j < statePos.size then
        if statePos[j].isSome then return none
        statePos := statePos.set j (some pos) hlt
      else return none
    | none =>
      if inArg?.isSome then return none
      inArg? := some (pos, a)
  let mut finalPos : Array Nat := #[]
  for p? in statePos do
    let some p := p? | return none
    finalPos := finalPos.push p
  return some (finalPos, inArg?)

private def matchReturnLeaves (stateTys : Array Expr) (leaves : List (List ProdStep × Expr)) :
    MetaM (Option (Array (List ProdStep) × Option (List ProdStep × Expr))) := asking do
  let k := stateTys.size
  let mut nextPaths : Array (Option (List ProdStep)) := Array.replicate k none
  let mut outLeaf? : Option (List ProdStep × Expr) := none
  for (path, ty) in leaves do
    let mut matched : Option Nat := none
    for hj : j in [0:k] do
      if ← isDefEqNoAssign ty stateTys[j] then
        if matched.isSome then return none
        matched := some j
    match matched with
    | some j =>
      if hlt : j < nextPaths.size then
        if nextPaths[j].isSome then return none
        nextPaths := nextPaths.set j (some path) hlt
      else return none
    | none =>
      if outLeaf?.isSome then return none
      outLeaf? := some (path, ty)
  let mut finalPaths : Array (List ProdStep) := #[]
  for p? in nextPaths do
    let some p := p? | return none
    finalPaths := finalPaths.push p
  return some (finalPaths, outLeaf?)

def readSpecWith (indVal : InductiveVal) (us : List Level) (as : Array Expr)
    (checkType0 : Bool) : MetaM BehaviourSpec := asking do
  let fail {α : Type} (why : String) : MetaM α :=
    throwError "LeanIntent.CoveredBehaviour: `{.ofConstName indVal.name}` is not covered: {why}"
  let some c := indVal.ctors.head? | fail "it has no constructor"
  let info ← getConstInfoCtor c
  let type ← instantiateForall (info.type.instantiateLevelParams info.levelParams us) as
  forallTelescope type fun fs _ => do
    if fs.isEmpty then
      fail "it has no fields"
    let mut plainTypeIdxs : Array Nat := #[]
    let mut famTypeFields : Array (Nat × Expr) := #[]
    let mut nonTypeFields : Array (Nat × Expr × Bool) := #[]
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
          plainTypeIdxs := plainTypeIdxs.push idx
        | some .prop =>
          nonTypeFields := nonTypeFields.push (idx, fTy.cleanupAnnotations, false)
        | none =>
          fail "a carried state type lives in a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
      else
        let isTypeFam ← forallTelescopeReducing fTy fun args ret => do
          if args.isEmpty then return (0, none)
          match ← whnf ret with
          | .sort l =>
            match MachineDeclared.sortKind? l with
            | some (.type _) =>
              if h1 : args.size = 1 then
                let dom ← inferType args[0]
                return (1, some dom.cleanupAnnotations)
              else
                return (1, none)
            | some .prop =>
              return (0, none)
            | none =>
              return (2, none)
          | _ => return (0, none)
        if isTypeFam.1 == 1 then
          let some dom := isTypeFam.2
            | fail "a carried type-family field takes more than one index argument"
          if MachineDeclared.namesAny dom fs then
            fail "the index type of a carried type-family field names a field"
          let .sort domSort ← whnf (← inferType dom)
            | fail "the index type of a carried type-family field does not live in a sort"
          if (MachineDeclared.sortKind? domSort).isNone then
            fail "the index type of a carried type-family field lives in a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
          famTypeFields := famTypeFields.push (idx, dom)
        else if isTypeFam.1 == 2 then
          fail "a carried type-family field returns a `Sort` universe that may instantiate to `Prop`, not a `Type` universe"
        else
          let isFn := fTyW.isForall
          nonTypeFields := nonTypeFields.push (idx, fTy.cleanupAnnotations, isFn)
    if plainTypeIdxs.isEmpty && famTypeFields.isEmpty then
      fail "it carries no state type or type-family field"
    if !plainTypeIdxs.isEmpty && !famTypeFields.isEmpty then
      fail "it mixes plain carried type fields with a carried type-family field"
    let checkCoveredTy (what : String) (ty : Expr) : MetaM Level := do
      if MachineDeclared.namesAny ty fs then
        fail s!"the {what} type names a field"
      if (← whnf ty).isSort then
        fail s!"its {what} type is a sort, which has no code"
      let .sort s ← whnf (← inferType ty)
        | fail s!"its {what} type is not a type of `Type`"
      if checkType0 then
        if s.normalize != Level.one then
          fail s!"its {what} type is not a type of `Type`"
      else
        unless MachineDeclared.sortKind? s matches some (.type _) do
          fail s!"its {what} type is not a type of `Type`"
      return s
    if !famTypeFields.isEmpty then
      let #[(famIdx, domTy)] := famTypeFields
        | fail "it carries more than one type-family field"
      let some famFVar := fs[famIdx]?
        | fail "internal field index out of bounds"
      let isNatDom ← isDefEqNoAssign domTy (mkConst ``Nat)
      let state0? : Option Expr :=
        if isNatDom then some (mkApp famFVar (mkNatLit 0)) else none
      let mut phasedInit? : Option Nat := none
      if let some st0 := state0? then
        for (idx, fTy, _) in nonTypeFields do
          if ← isDefEqNoAssign fTy st0 then
            if phasedInit?.isSome then
              fail "it has more than one initial value of its step-indexed state"
            phasedInit? := some idx
      if let some initIdx := phasedInit? then
        let mut stepCand? : Option (Nat × Bool × Nat × Option (Nat × Expr) ×
            Option (List ProdStep × Expr) × List ProdStep) := none
        let mut obsFields : Array (Nat × Expr) := #[]
        for (idx, fTy, isFn) in nonTypeFields do
          if idx == initIdx then continue
          if !isFn then
            if MachineDeclared.namesAny fTy #[famFVar] then
              fail "an extra non-function field depends on the carried state family"
            continue
          let classified ← forallTelescopeReducing fTy fun args ret => do
            if args.size < 2 then return (0, none, none, none, none)
            let some a0 := args[0]? | return (0, none, none, none, none)
            unless ← isDefEqNoAssign (← inferType a0) (mkConst ``Nat) do
              return (0, none, none, none, none)
            let stN := mkApp famFVar a0
            let stSucc := mkApp famFVar (mkApp2 (mkConst ``Nat.add) a0 (mkNatLit 1))
            let restArgs := args.extract 1 args.size
            let mut stPos? : Option Nat := none
            let mut inArg? : Option (Nat × Expr) := none
            let mut badArg := false
            for h : j in [0:restArgs.size] do
              let aTy := (← inferType restArgs[j]).cleanupAnnotations
              if ← isDefEqNoAssign aTy stN then
                if stPos?.isSome then badArg := true else stPos? := some (j + 1)
              else
                if inArg?.isSome || MachineDeclared.namesAny aTy #[a0] then badArg := true
                else inArg? := some (j + 1, aTy)
            if badArg then return (0, none, none, none, none)
            let some stPos := stPos? | return (0, none, none, none, none)
            if restArgs.size == 1 && !MachineDeclared.namesAny ret #[famFVar] &&
                !MachineDeclared.namesAny ret args then
              return (2, some stPos, none, some ([], ret.cleanupAnnotations), none)
            let leaves ← splitProds 64 #[famFVar] ret []
            let mut nextPath? : Option (List ProdStep) := none
            let mut outLeaf? : Option (List ProdStep × Expr) := none
            let mut badRet := false
            for (p, lTy) in leaves do
              if ← isDefEqNoAssign lTy stSucc then
                if nextPath?.isSome then badRet := true else nextPath? := some p
              else
                if outLeaf?.isSome || MachineDeclared.namesAny lTy args then badRet := true
                else outLeaf? := some (p, lTy)
            if badRet then return (0, none, none, none, none)
            let some nextPath := nextPath? | return (0, none, none, none, none)
            return (1, some stPos, inArg?, outLeaf?, some nextPath)
          match classified with
          | (1, some stPos, inArg?, outLeaf?, some nextPath) =>
            if stepCand?.isSome then
              fail "it has more than one step field"
            stepCand? := some (idx, outLeaf?.isSome, stPos, inArg?, outLeaf?, nextPath)
          | (2, some _, none, some (_, outTy), none) =>
            obsFields := obsFields.push (idx, outTy)
          | _ =>
            fail "it has a function field outside the step-indexed machine's step and observations"
        let some (stepIdx, hasOut, stPos, inArg?, outLeaf?, nextPath) := stepCand?
          | fail "it has no step field for its step-indexed state"
        if hasOut && !obsFields.isEmpty then
          fail "it has both a step returning an output and separate observation fields"
        if !hasOut && obsFields.isEmpty then
          fail "its step returns no output and it has no observation field"
        let stateForm := StateForm.phased famIdx initIdx
        match inArg?, outLeaf? with
        | some (inPos, inTy), some (outPath, outTy) =>
          let inSort ← checkCoveredTy "input" inTy
          let outSort ← checkCoveredTy "output" outTy
          return {
            stateForm
            transForm := .mealy stepIdx #[stPos] inPos inTy outTy outPath #[nextPath]
            inTy? := some inTy
            outTy
            inSort? := some inSort
            outSorts := #[outSort]
          }
        | none, some (outPath, outTy) =>
          let outSort ← checkCoveredTy "output" outTy
          return {
            stateForm
            transForm := .autoMealy stepIdx #[stPos] outTy outPath #[nextPath]
            inTy? := none
            outTy
            inSort? := none
            outSorts := #[outSort]
          }
        | some (inPos, inTy), none =>
          let inSort ← checkCoveredTy "input" inTy
          let mut outSorts := #[]
          for (_, oTy) in obsFields do
            outSorts := outSorts.push (← checkCoveredTy "output" oTy)
          let outTy ← packTypes (obsFields.toList.map (·.2))
          return {
            stateForm
            transForm := .moore stepIdx #[stPos] inPos inTy #[nextPath]
              (obsFields.map fun (oi, oTy) => (oi, #[1], oTy))
            inTy? := some inTy
            outTy
            inSort? := some inSort
            outSorts
          }
        | none, none =>
          let mut outSorts := #[]
          for (_, oTy) in obsFields do
            outSorts := outSorts.push (← checkCoveredTy "output" oTy)
          let outTy ← packTypes (obsFields.toList.map (·.2))
          return {
            stateForm
            transForm := .autoMoore stepIdx #[stPos] #[nextPath]
              (obsFields.map fun (oi, oTy) => (oi, #[1], oTy))
            inTy? := none
            outTy
            inSort? := none
            outSorts
          }
      let keyedStateTy := Expr.forallE `k domTy (mkApp famFVar (.bvar 0)) .default
      let .sort keyedSort ← whnf (← inferType keyedStateTy)
        | fail "its keyed state type does not live in a `Type` universe"
      unless MachineDeclared.sortKind? keyedSort matches some (.type _) do
        fail "its keyed state type lives in a `Sort` universe that may instantiate outside `Type`"
      let mut keyedInit? : Option Nat := none
      for (idx, fTy, _) in nonTypeFields do
        if ← isDefEqNoAssign fTy keyedStateTy then
          if keyedInit?.isSome then
            fail "it has more than one initial value of its keyed state"
          keyedInit? := some idx
      let some initIdx := keyedInit?
        | fail "it has no initial value of its carried type-family state"
      let stateTys := #[keyedStateTy]
      let stateFVars := #[famFVar]
      let mut stepCand? : Option (Nat × Array Nat × Option (Nat × Expr) ×
          Array (List ProdStep) × Option (List ProdStep × Expr)) := none
      let mut obsFields : Array (Nat × Array Nat × Expr) := #[]
      for (idx, fTy, isFn) in nonTypeFields do
        if idx == initIdx then continue
        if !isFn then
          if MachineDeclared.namesAny fTy stateFVars then
            fail "an extra non-function field depends on the carried state family"
          continue
        let classified ← forallTelescopeReducing fTy fun args ret => do
          let mut argTys := #[]
          let mut depArg := false
          for h : j in [0:args.size] do
            let aTy := (← inferType args[j]).cleanupAnnotations
            if MachineDeclared.namesAny aTy (args.extract 0 j) then depArg := true
            argTys := argTys.push aTy
          if depArg || MachineDeclared.namesAny ret args then
            return (0, #[], none, #[], none)
          let some (sPos, inArg?) ← matchArgsPlain stateTys argTys
            | return (0, #[], none, #[], none)
          if inArg?.isNone && !MachineDeclared.namesAny ret stateFVars then
            return (2, sPos, none, #[], some ([], ret.cleanupAnnotations))
          let leaves ← splitProds 64 stateFVars ret []
          let some (nextPaths, outLeaf?) ← matchReturnLeaves stateTys leaves
            | return (0, #[], none, #[], none)
          return (1, sPos, inArg?, nextPaths, outLeaf?)
        match classified with
        | (1, sPos, inArg?, nextPaths, outLeaf?) =>
          if stepCand?.isSome then fail "it has more than one step field"
          stepCand? := some (idx, sPos, inArg?, nextPaths, outLeaf?)
        | (2, sPos, none, _, some (_, outTy)) =>
          obsFields := obsFields.push (idx, sPos, outTy)
        | _ =>
          fail "it has a function field outside the machine's step and observations"
      let some (stepIdx, sPos, inArg?, nextPaths, outLeaf?) := stepCand?
        | fail "it has no step field"
      if outLeaf?.isSome && !obsFields.isEmpty then
        fail "it has both a step returning an output and separate observation fields"
      if outLeaf?.isNone && obsFields.isEmpty then
        fail "its step returns no output and it has no observation field"
      let stateForm := StateForm.keyed famIdx domTy initIdx
      match inArg?, outLeaf? with
      | some (inPos, inTy), some (outPath, outTy) =>
        let inSort ← checkCoveredTy "input" inTy
        let outSort ← checkCoveredTy "output" outTy
        return {
          stateForm
          transForm := .mealy stepIdx sPos inPos inTy outTy outPath nextPaths
          inTy? := some inTy
          outTy
          inSort? := some inSort
          outSorts := #[outSort]
        }
      | none, some (outPath, outTy) =>
        let outSort ← checkCoveredTy "output" outTy
        return {
          stateForm
          transForm := .autoMealy stepIdx sPos outTy outPath nextPaths
          inTy? := none
          outTy
          inSort? := none
          outSorts := #[outSort]
        }
      | some (inPos, inTy), none =>
        let inSort ← checkCoveredTy "input" inTy
        let mut outSorts := #[]
        for (_, _, oTy) in obsFields do
          outSorts := outSorts.push (← checkCoveredTy "output" oTy)
        let outTy ← packTypes (obsFields.toList.map (·.2.2))
        return {
          stateForm
          transForm := .moore stepIdx sPos inPos inTy nextPaths obsFields
          inTy? := some inTy
          outTy
          inSort? := some inSort
          outSorts
        }
      | none, none =>
        let mut outSorts := #[]
        for (_, _, oTy) in obsFields do
          outSorts := outSorts.push (← checkCoveredTy "output" oTy)
        let outTy ← packTypes (obsFields.toList.map (·.2.2))
        return {
          stateForm
          transForm := .autoMoore stepIdx sPos nextPaths obsFields
          inTy? := none
          outTy
          inSort? := none
          outSorts
        }
    let stateFVars := plainTypeIdxs.filterMap fun idx => fs[idx]?
    if stateFVars.size != plainTypeIdxs.size then
      fail "internal state field index out of bounds"
    let mut initIdxs : Array (Option Nat) := Array.replicate plainTypeIdxs.size none
    let mut initSet : Array Nat := #[]
    for (idx, fTy, _) in nonTypeFields do
      let mut matched : Option Nat := none
      for hj : j in [0:stateFVars.size] do
        if ← isDefEqNoAssign fTy stateFVars[j] then
          if matched.isSome then fail "ambiguous initial value field"
          matched := some j
      if let some j := matched then
        if hlt : j < initIdxs.size then
          if initIdxs[j].isSome then
            fail "it has more than one initial value for one of its carried state types"
          initIdxs := initIdxs.set j (some idx) hlt
          initSet := initSet.push idx
    let mut finalInitIdxs : Array Nat := #[]
    for i? in initIdxs do
      let some i := i? | fail "one of its carried state types has no initial value field"
      finalInitIdxs := finalInitIdxs.push i
    let mut stepCand? : Option (Nat × Array Nat × Option (Nat × Expr) ×
        Array (List ProdStep) × Option (List ProdStep × Expr)) := none
    let mut obsFields : Array (Nat × Array Nat × Expr) := #[]
    for (idx, fTy, isFn) in nonTypeFields do
      if initSet.contains idx then continue
      if !isFn then
        if MachineDeclared.namesAny fTy stateFVars then
          fail "an extra non-function field depends on a carried state type"
        continue
      let classified ← forallTelescopeReducing fTy fun args ret => do
        let mut argTys := #[]
        let mut depArg := false
        for h : j in [0:args.size] do
          let aTy := (← inferType args[j]).cleanupAnnotations
          if MachineDeclared.namesAny aTy (args.extract 0 j) then depArg := true
          argTys := argTys.push aTy
        if depArg || MachineDeclared.namesAny ret args then
          return (0, #[], none, #[], none)
        let some (sPos, inArg?) ← matchArgsPlain stateFVars argTys
          | return (0, #[], none, #[], none)
        if inArg?.isNone && !MachineDeclared.namesAny ret stateFVars then
          return (2, sPos, none, #[], some ([], ret.cleanupAnnotations))
        let leaves ← splitProds 64 stateFVars ret []
        let some (nextPaths, outLeaf?) ← matchReturnLeaves stateFVars leaves
          | return (0, #[], none, #[], none)
        return (1, sPos, inArg?, nextPaths, outLeaf?)
      match classified with
      | (1, sPos, inArg?, nextPaths, outLeaf?) =>
        if stepCand?.isSome then fail "it has more than one step field"
        stepCand? := some (idx, sPos, inArg?, nextPaths, outLeaf?)
      | (2, sPos, none, _, some (_, outTy)) =>
        obsFields := obsFields.push (idx, sPos, outTy)
      | _ =>
        fail "it has a function field outside the machine's step and observations"
    let some (stepIdx, sPos, inArg?, nextPaths, outLeaf?) := stepCand?
      | fail "it has no step field"
    if outLeaf?.isSome && !obsFields.isEmpty then
      fail "it has both a step returning an output and separate observation fields"
    if outLeaf?.isNone && obsFields.isEmpty then
      fail "its step returns no output and it has no observation field"
    let stateForm := StateForm.plain plainTypeIdxs finalInitIdxs
    match inArg?, outLeaf? with
    | some (inPos, inTy), some (outPath, outTy) =>
      let inSort ← checkCoveredTy "input" inTy
      let outSort ← checkCoveredTy "output" outTy
      return {
        stateForm
        transForm := .mealy stepIdx sPos inPos inTy outTy outPath nextPaths
        inTy? := some inTy
        outTy
        inSort? := some inSort
        outSorts := #[outSort]
      }
    | none, some (outPath, outTy) =>
      let outSort ← checkCoveredTy "output" outTy
      return {
        stateForm
        transForm := .autoMealy stepIdx sPos outTy outPath nextPaths
        inTy? := none
        outTy
        inSort? := none
        outSorts := #[outSort]
      }
    | some (inPos, inTy), none =>
      let inSort ← checkCoveredTy "input" inTy
      let mut outSorts := #[]
      for (_, _, oTy) in obsFields do
        outSorts := outSorts.push (← checkCoveredTy "output" oTy)
      let outTy ← packTypes (obsFields.toList.map (·.2.2))
      return {
        stateForm
        transForm := .moore stepIdx sPos inPos inTy nextPaths obsFields
        inTy? := some inTy
        outTy
        inSort? := some inSort
        outSorts
      }
    | none, none =>
      let mut outSorts := #[]
      for (_, _, oTy) in obsFields do
        outSorts := outSorts.push (← checkCoveredTy "output" oTy)
      let outTy ← packTypes (obsFields.toList.map (·.2.2))
      return {
        stateForm
        transForm := .autoMoore stepIdx sPos nextPaths obsFields
        inTy? := none
        outTy
        inSort? := none
        outSorts
      }

def readSpec (indVal : InductiveVal) (us : List Level) (as : Array Expr) : MetaM BehaviourSpec :=
  asking <| readSpecWith indVal us as true

@[expose] def shapeExpr (spec : BehaviourSpec) : Expr :=
  match spec.transForm with
  | .mealy _ _ _ inTy outTy _ _ => mkApp2 (mkConst ``BehaviourShape.mealy) inTy outTy
  | .moore _ _ _ inTy _ _ => mkApp2 (mkConst ``BehaviourShape.moore) inTy spec.outTy
  | .autoMealy _ _ outTy _ _ => mkApp (mkConst ``BehaviourShape.autonomous) outTy
  | .autoMoore .. => mkApp (mkConst ``BehaviourShape.autonomous) spec.outTy

private def assembleArgs (total : Nat) (stateArgPos : Array Nat) (sParts : Array Expr)
    (extra? : Option (Nat × Expr)) : MetaM (Array Expr) := asking do
  let mut slots : Array (Option Expr) := Array.replicate total none
  for h : j in [0:stateArgPos.size] do
    let pos := stateArgPos[j]
    let some sv := sParts[j]? | throwError "LeanIntent.CoveredBehaviour: missing state argument"
    if hp : pos < slots.size then
      slots := slots.set pos (some sv) hp
    else throwError "LeanIntent.CoveredBehaviour: argument position out of bounds"
  if let some (ePos, eVal) := extra? then
    if hp : ePos < slots.size then
      slots := slots.set ePos (some eVal) hp
    else throwError "LeanIntent.CoveredBehaviour: input argument position out of bounds"
  let mut out := #[]
  for v? in slots do
    let some v := v? | throwError "LeanIntent.CoveredBehaviour: unfilled argument position"
    out := out.push v
  return out

private def getField (fieldVals : Array Expr) (idx : Nat) : MetaM Expr := asking do
  let some v := fieldVals[idx]?
    | throwError "LeanIntent.CoveredBehaviour: field index {idx} out of bounds"
  return v

def buildBehaviourExpr (spec : BehaviourSpec) (fieldVals : Array Expr) : MetaM Expr := asking do
  match spec.stateForm with
  | .phased famIdx initIdx =>
    let famVal ← getField fieldVals famIdx
    let initVal ← getField fieldVals initIdx
    match spec.transForm with
    | .mealy stepIdx sPos inPos inTy _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let some stPos := sPos[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased state arg"
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased next path"
      let packedStep ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s =>
          withLocalDeclD `i inTy fun i => do
            let args := if stPos < inPos then #[n, s, i] else #[n, i, s]
            let res := mkAppN stepVal args
            let oVal ← applyProdPath outPath res
            let nVal ← applyProdPath nextPath res
            mkLambdaFVars #[n, s, i] (← mkAppM ``Prod.mk #[oVal, nVal])
      let m ← mkAppM ``PhasedMachine.mk #[famVal, initVal, packedStep]
      mkAppM ``PhasedMachine.behaviour #[m]
    | .moore stepIdx sPos inPos inTy nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let some stPos := sPos[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased state arg"
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased next path"
      let packedStep ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s =>
          withLocalDeclD `i inTy fun i => do
            let args := if stPos < inPos then #[n, s, i] else #[n, i, s]
            let res ← applyProdPath nextPath (mkAppN stepVal args)
            mkLambdaFVars #[n, s, i] res
      let packedObs ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s => do
          let mut vals : List Expr := []
          for (oi, _, _) in obsFields do
            let ov ← getField fieldVals oi
            vals := vals ++ [mkApp2 ov n s]
          mkLambdaFVars #[n, s] (← packVals vals)
      let m ← mkAppM ``PhasedMooreMachine.mk #[famVal, initVal, packedStep, packedObs]
      mkAppM ``PhasedMooreMachine.behaviour #[m]
    | .autoMealy stepIdx _ _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased next path"
      let packedStep ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s => do
          let res := mkApp2 stepVal n s
          let oVal ← applyProdPath outPath res
          let nVal ← applyProdPath nextPath res
          mkLambdaFVars #[n, s] (← mkAppM ``Prod.mk #[oVal, nVal])
      let m ← mkAppM ``PhasedAutoMachine.mk #[famVal, initVal, packedStep]
      mkAppM ``PhasedAutoMachine.behaviour #[m]
    | .autoMoore stepIdx _ nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing phased next path"
      let packedStep ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s => do
          let res ← applyProdPath nextPath (mkApp2 stepVal n s)
          mkLambdaFVars #[n, s] res
      let packedObs ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkApp famVal n) fun s => do
          let mut vals : List Expr := []
          for (oi, _, _) in obsFields do
            let ov ← getField fieldVals oi
            vals := vals ++ [mkApp2 ov n s]
          mkLambdaFVars #[n, s] (← packVals vals)
      let m ← mkAppM ``PhasedAutoMooreMachine.mk #[famVal, initVal, packedStep, packedObs]
      mkAppM ``PhasedAutoMooreMachine.behaviour #[m]
  | .keyed famIdx keyTy initIdx =>
    let famVal ← getField fieldVals famIdx
    let initVal ← getField fieldVals initIdx
    let packedTy := Expr.forallE `k keyTy (mkApp famVal (.bvar 0)) .default
    match spec.transForm with
    | .mealy stepIdx sPos inPos inTy _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing next path"
      let packedStep ← withLocalDeclD `s packedTy fun s =>
        withLocalDeclD `i inTy fun i => do
          let args ← assembleArgs 2 sPos #[s] (some (inPos, i))
          let res := mkAppN stepVal args
          let oVal ← applyProdPath outPath res
          let nVal ← applyProdPath nextPath res
          mkLambdaFVars #[s, i] (← mkAppM ``Prod.mk #[oVal, nVal])
      let m ← mkAppM ``HigherMachine.mk #[packedTy, initVal, packedStep]
      mkAppM ``HigherMachine.behaviour #[m]
    | .moore stepIdx sPos inPos inTy nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing next path"
      let packedStep ← withLocalDeclD `s packedTy fun s =>
        withLocalDeclD `i inTy fun i => do
          let args ← assembleArgs 2 sPos #[s] (some (inPos, i))
          let res ← applyProdPath nextPath (mkAppN stepVal args)
          mkLambdaFVars #[s, i] res
      let packedObs ← withLocalDeclD `s packedTy fun s => do
        let mut vals : List Expr := []
        for (oi, _, _) in obsFields do
          let ov ← getField fieldVals oi
          vals := vals ++ [mkApp ov s]
        mkLambdaFVars #[s] (← packVals vals)
      let m ← mkAppM ``MooreMachine.mk #[packedTy, initVal, packedStep, packedObs]
      mkAppM ``MooreMachine.behaviour #[m]
    | .autoMealy stepIdx _ _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing next path"
      let packedStep ← withLocalDeclD `s packedTy fun s => do
        let res := mkApp stepVal s
        let oVal ← applyProdPath outPath res
        let nVal ← applyProdPath nextPath res
        mkLambdaFVars #[s] (← mkAppM ``Prod.mk #[oVal, nVal])
      let m ← mkAppM ``AutoMachine.mk #[packedTy, initVal, packedStep]
      mkAppM ``AutoMachine.behaviour #[m]
    | .autoMoore stepIdx _ nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let some nextPath := nextPaths[0]? | throwError "LeanIntent.CoveredBehaviour: missing next path"
      let packedStep ← withLocalDeclD `s packedTy fun s => do
        let res ← applyProdPath nextPath (mkApp stepVal s)
        mkLambdaFVars #[s] res
      let packedObs ← withLocalDeclD `s packedTy fun s => do
        let mut vals : List Expr := []
        for (oi, _, _) in obsFields do
          let ov ← getField fieldVals oi
          vals := vals ++ [mkApp ov s]
        mkLambdaFVars #[s] (← packVals vals)
      let m ← mkAppM ``AutoMooreMachine.mk #[packedTy, initVal, packedStep, packedObs]
      mkAppM ``AutoMooreMachine.behaviour #[m]
  | .plain stateIdxs initIdxs =>
    let k := stateIdxs.size
    let stateTys ← stateIdxs.toList.mapM (getField fieldVals)
    let initVals ← initIdxs.toList.mapM (getField fieldVals)
    let packedTy ← packTypes stateTys
    let packedInit ← packVals initVals
    match spec.transForm with
    | .mealy stepIdx sPos inPos inTy _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let packedStep ← withLocalDeclD `s packedTy fun s =>
        withLocalDeclD `i inTy fun i => do
          let sParts ← unpackVal k s
          let args ← assembleArgs (k + 1) sPos sParts (some (inPos, i))
          let res := mkAppN stepVal args
          let oVal ← applyProdPath outPath res
          let nextParts ← nextPaths.toList.mapM fun p => applyProdPath p res
          let nextPacked ← packVals nextParts
          mkLambdaFVars #[s, i] (← mkAppM ``Prod.mk #[oVal, nextPacked])
      let m ← mkAppM ``HigherMachine.mk #[packedTy, packedInit, packedStep]
      mkAppM ``HigherMachine.behaviour #[m]
    | .moore stepIdx sPos inPos inTy nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let packedStep ← withLocalDeclD `s packedTy fun s =>
        withLocalDeclD `i inTy fun i => do
          let sParts ← unpackVal k s
          let args ← assembleArgs (k + 1) sPos sParts (some (inPos, i))
          let res := mkAppN stepVal args
          let nextParts ← nextPaths.toList.mapM fun p => applyProdPath p res
          mkLambdaFVars #[s, i] (← packVals nextParts)
      let packedObs ← withLocalDeclD `s packedTy fun s => do
        let sParts ← unpackVal k s
        let mut vals : List Expr := []
        for (oi, obsPos, _) in obsFields do
          let ov ← getField fieldVals oi
          let args ← assembleArgs k obsPos sParts none
          vals := vals ++ [mkAppN ov args]
        mkLambdaFVars #[s] (← packVals vals)
      let m ← mkAppM ``MooreMachine.mk #[packedTy, packedInit, packedStep, packedObs]
      mkAppM ``MooreMachine.behaviour #[m]
    | .autoMealy stepIdx sPos _ outPath nextPaths =>
      let stepVal ← getField fieldVals stepIdx
      let packedStep ← withLocalDeclD `s packedTy fun s => do
        let sParts ← unpackVal k s
        let args ← assembleArgs k sPos sParts none
        let res := mkAppN stepVal args
        let oVal ← applyProdPath outPath res
        let nextParts ← nextPaths.toList.mapM fun p => applyProdPath p res
        let nextPacked ← packVals nextParts
        mkLambdaFVars #[s] (← mkAppM ``Prod.mk #[oVal, nextPacked])
      let m ← mkAppM ``AutoMachine.mk #[packedTy, packedInit, packedStep]
      mkAppM ``AutoMachine.behaviour #[m]
    | .autoMoore stepIdx sPos nextPaths obsFields =>
      let stepVal ← getField fieldVals stepIdx
      let packedStep ← withLocalDeclD `s packedTy fun s => do
        let sParts ← unpackVal k s
        let args ← assembleArgs k sPos sParts none
        let res := mkAppN stepVal args
        let nextParts ← nextPaths.toList.mapM fun p => applyProdPath p res
        mkLambdaFVars #[s] (← packVals nextParts)
      let packedObs ← withLocalDeclD `s packedTy fun s => do
        let sParts ← unpackVal k s
        let mut vals : List Expr := []
        for (oi, obsPos, _) in obsFields do
          let ov ← getField fieldVals oi
          let args ← assembleArgs k obsPos sParts none
          vals := vals ++ [mkAppN ov args]
        mkLambdaFVars #[s] (← packVals vals)
      let m ← mkAppM ``AutoMooreMachine.mk #[packedTy, packedInit, packedStep, packedObs]
      mkAppM ``AutoMooreMachine.behaviour #[m]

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
    let .app (.app (.app _ α) sExpr) obsExpr := body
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
    let instIndTy ← instantiateForall (indVal.type.instantiateLevelParams indVal.levelParams us) as
    match ← whnf instIndTy with
    | .sort l =>
      unless MachineDeclared.sortKind? l matches some (.type _) do
        return ← fail "the type does not live in a `Type` universe"
    | _ =>
      return ← fail "the type does not live in a `Type` universe"
    let some ctorName := indVal.ctors.head?
      | return ← fail s!"the handler does not cover `{T}`: it has no constructor"
    let spec ← try readSpec indVal us as
      catch ex => return ← fail (← ex.toMessageData.toString)
    let kernelEq (a b : Expr) : MetaM Bool := do
      return Kernel.isDefEq (← getEnv) (← getLCtx) a b matches .ok true
    unless ← kernelEq α (mkAppN (mkConst T us) as) do
      return ← fail "Lean's kernel does not find the type to be its declaration applied to its parameters"
    unless ← kernelEq sExpr (shapeExpr spec) do
      return ← fail "Lean's kernel does not find its behaviour shape to be the one the declaration fixes"
    let ctorInfo ← getConstInfoCtor ctorName
    let ctorType ← instantiateForall (ctorInfo.type.instantiateLevelParams ctorInfo.levelParams us) as
    let bad? ← forallTelescope ctorType fun fs _ => do
      let expected ← try buildBehaviourExpr spec fs
        catch ex => return some (← ex.toMessageData.toString)
      let lhs := mkApp obsExpr (mkAppN (mkConst ctorName us) (as ++ fs))
      if ← kernelEq lhs expected then
        return none
      else
        return some s!"its reading does not agree with the canonical behaviour on `{ctorName}` applied to its fields"
    if let some why := bad? then
      return ← fail why
    return (some ty, none)

def mkCoveredBehaviour (declName : Name) : CommandElabM Unit := askingIn fun env loaded => do
  let indVal ← getConstInfoInduct declName
  if builtinTypes.contains indVal.name then
    throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` is already covered by the library itself"
  if let some why := refusal? env loaded indVal then
    throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` is not covered: {why}"
  let instName := (← getCurrNamespace) ++
    (← liftTermElabM <| Deriving.mkInstName ``CoveredBehaviour declName)
  let act ← Declared.writtenName
  let obsName := act (instName ++ `obs)
  let standsName := act (instName ++ `stands)
  let instName' := act instName
  let ctor ← liftTermElabM standsDecl
  liftTermElabM do
    let usAll := indVal.levelParams.map Level.param
    let typeAll := indVal.type.instantiateLevelParams indVal.levelParams usAll
    let constrained ← forallBoundedTelescope typeAll indVal.numParams fun xs _ => do
      let spec0 ← readSpecWith indVal usAll xs false
      let inPs := match spec0.inSort? with
        | some l => MachineDeclared.levelParamNames l
        | none => []
      let outPs := spec0.outSorts.foldl (fun acc l => acc ++ MachineDeclared.levelParamNames l) []
      return inPs ++ outPs
    let keptParams := indVal.levelParams.filter fun u => !constrained.contains u
    let keptUs := keptParams.map Level.param
    let us := indVal.levelParams.map fun u =>
      if constrained.contains u then Level.zero else Level.param u
    let type := indVal.type.instantiateLevelParams indVal.levelParams us
    forallBoundedTelescope type indVal.numParams fun xs body => do
      withNewBinderInfos (xs.filterMap fun x => x.fvarId?.map (·, .implicit)) do
        let wLevel ← match ← whnf body with
          | .sort l =>
            match MachineDeclared.sortKind? l with
            | some (.type w) => pure w
            | _ =>
              throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` is not covered: it does not live in a `Type` universe"
          | _ =>
            throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` is not covered: it does not live in a `Type` universe"
        let spec ← readSpec indVal us xs
        let W := mkAppN (mkConst declName us) xs
        let sExpr := shapeExpr spec
        let obsTy := mkApp (mkConst ``BehaviourShape.Obs) sExpr
        let some ctorName := indVal.ctors.head?
          | throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` has no constructor"
        let ctorInfo ← getConstInfoCtor ctorName
        let ctorType ← instantiateForall
          (ctorInfo.type.instantiateLevelParams ctorInfo.levelParams us) xs
        let emitAll (instBinders : Array Expr) (sc : Expr) : TermElabM Unit := do
          if (← synthInstance? (mkApp (mkConst ``CoveredBehaviour [wLevel]) W)).isSome then
            throwError "LeanIntent.CoveredBehaviour: `{.ofConstName declName}` is already covered by `CoveredBehaviour`"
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
            let obsBody ← buildBehaviourExpr spec subProjs
            Declared.addFunLevels obsName keptParams (xs.push w) obsTy obsBody false
          let obsApp := mkAppN (mkConst obsName keptUs) xs
          Declared.addFunLevels standsName keptParams xs
            (mkApp3 (mkConst ``Behaviour.Stands [wLevel]) W sExpr obsApp)
            (mkApp3 (mkConst ctor [wLevel]) W sExpr obsApp) true
          Declared.addFunLevels instName' keptParams (xs ++ instBinders)
            (mkApp (mkConst ``CoveredBehaviour [wLevel]) W)
            (mkAppN (mkConst ``CoveredBehaviour.mk [wLevel])
              #[W, sExpr, sc, obsApp, mkAppN (mkConst standsName keptUs) xs]) false
        match spec.transForm with
        | .mealy _ _ _ inTy outTy _ _ =>
          withLocalDecl `instIn .instImplicit (mkApp (mkConst ``HasCode) inTy) fun iI =>
            withLocalDecl `instOut .instImplicit (mkApp (mkConst ``HasCode) outTy) fun iO =>
              emitAll #[iI, iO] (mkApp4 (mkConst ``BehaviourShape.Covered.mealy) inTy outTy iI iO)
        | .moore _ _ _ inTy _ _ =>
          withLocalDecl `instIn .instImplicit (mkApp (mkConst ``HasCode) inTy) fun iI =>
            withLocalDecl `instOut .instImplicit (mkApp (mkConst ``HasCode) spec.outTy) fun iO =>
              emitAll #[iI, iO] (mkApp4 (mkConst ``BehaviourShape.Covered.moore) inTy spec.outTy iI iO)
        | .autoMealy .. | .autoMoore .. =>
          withLocalDecl `instOut .instImplicit (mkApp (mkConst ``HasCode) spec.outTy) fun iO =>
            emitAll #[iO] (mkApp2 (mkConst ``BehaviourShape.Covered.autonomous) spec.outTy iO)
        addInstance instName' .global (prio := 1000)
  let (_, why?) ← liftTermElabM <| withoutExporting do
    checkAttestation ctor (← getConstInfo standsName)
  if let some why := why? then
    throwError "LeanIntent.CoveredBehaviour: the coverage written for `{.ofConstName declName}` fails the audit of declared types' codes: {why}"

def handler (declNames : Array Name) : CommandElabM Bool := asking do
  unless ← declNames.allM isInductive do
    return false
  if (← getEnv).header.isModule && declNames.any isPrivateName then
    let pub := declNames.toList.filter (!isPrivateName ·)
    unless pub.isEmpty do
      throwError "LeanIntent.CoveredBehaviour: {MessageData.andList (pub.map fun n => m!"`{.ofConstName n}`")} cannot be derived by this command: the command also derives a structure that is not public, so Lean would make every coverage it writes private; derive the public structures in a command of their own"
  let hidden := (← getEnv).header.isModule && !(← getScope).isPublic
  withScope (fun sc => { sc with
    isNoncomputable := sc.isNoncomputable || hidden
    varDecls := #[]
    varUIds := #[]
    includedVars := []
    omittedVars := []
    levelNames := [] }) do
    for n in declNames do
      mkCoveredBehaviour n
  return true

end LeanIntent.BehaviourDeclared
