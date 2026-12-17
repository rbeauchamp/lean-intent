module

public import LeanIntent.Required
public import LeanIntent.Required.ModuleName
public import LeanIntent.Implementation.Read

public section

namespace LeanIntent.Required.Read

open Lean Meta LeanIntent.Render LeanIntent.Confirmation.Read LeanIntent.Implementation.Read

@[expose] def sameDeclaration (own held : ConstantInfo) : Bool :=
  own.levelParams == held.levelParams && own.type == held.type &&
    match own, held with
    | .defnInfo a, .defnInfo b => a.value == b.value
    | .opaqueInfo _, .opaqueInfo _ | .axiomInfo _, .axiomInfo _ => true
    | _, _ => false

def ownDeclaration (c : Name) : MetaM (Name × ConstantInfo) := asking do
  let env ← getEnv
  match env.constants.map₁.findConstModIdxCached? c with
  | some idx =>
    let some m := Confirmation.Read.moduleName? env.header idx
      | throwError "the environment records no module of index {idx}, which declares {c}"
    match env.header.moduleData[idx]?.bind (·.constants.find? (·.name == c)) with
    | some own => return (m, own)
    | none =>
      throwError "the environment records {c} under the module {m}, which does not itself declare \
        it, so the module that declares it cannot be read"
  | none =>
    match env.constants.map₂.find? c with
    | some own => return (env.mainModule, own)
    | none =>
      throwError "the environment records {c} under no module, and the file being elaborated \
        does not declare it, so the module that declares it cannot be read"

def citedProof (e : Expr) : MetaM Cited := asking do
  match constOf? e with
  | none => return .term
  | some c =>
    let (m, own) ← ownDeclaration c
    match own with
    | .thmInfo _ =>
      let held ← getConstInfo c
      unless own.levelParams == held.levelParams && own.type == held.type do
        throwError "the module {m} declares the theorem {c} with another statement than the \
          environment holds for that name, so it is not read"
      return .thm ⟨m, c⟩
    | _ => return .other ⟨m, c⟩

def citedOf (e : Expr) : MetaM Cited := asking do
  let args ← ctorArgs e ``Proof.mk 2
  citedProof args[1]

def constantOf? (e : Expr) : MetaM (Option Implementation.Constant) := asking do
  match constOf? e with
  | none => return none
  | some c =>
    let (m, own) ← ownDeclaration c
    unless proofSafe own do
      throwError "{c} is unsafe or partial, so it is not read"
    let held ← getConstInfo c
    unless sameDeclaration own held do
      throwError "the module {m} declares {c}, and the environment holds another declaration of \
        that name, so it is not read"
    return some ⟨m, c⟩

def readO2Run (e : Expr) : MetaM O2RunEntry := asking do
  let e ← readWhnf e
  if e.isAppOfArity ``O2RunProof.proved 3 then
    let args ← ctorArgs e ``O2RunProof.proved 3
    return .proved (← citedProof args[2])
  else if e.isAppOfArity ``O2RunProof.deferred 4 then
    let args ← ctorArgs e ``O2RunProof.deferred 4
    let reason ← try strLit args[2] catch err =>
      throwError "the reason for deferring `O2Run` is not read as a string literal: \
        {err.toMessageData}"
    return .deferred reason
  else
    throwError "expected `LeanIntent.O2RunProof.proved` or `LeanIntent.O2RunProof.deferred`, \
      found{indentExpr e}"

def readDirection (e : Expr) : MetaM DirectionEntry := asking do
  let e ← readWhnf e
  if e.isAppOfArity ``ComparisonDirection.implies 4 then
    let args ← ctorArgs e ``ComparisonDirection.implies 4
    return .proved (← citedProof args[3])
  else if e.isAppOfArity ``ComparisonDirection.separates 5 then
    let args ← ctorArgs e ``ComparisonDirection.separates 5
    return .proved (← citedProof args[4])
  else if e.isAppOfArity ``ComparisonDirection.unproved 5 then
    let args ← ctorArgs e ``ComparisonDirection.unproved 5
    let reason ← try strLit args[3] catch err =>
      throwError "the reason for an unproved comparison direction is not read as a string literal: \
        {err.toMessageData}"
    return .unproved reason
  else
    throwError "expected a `LeanIntent.ComparisonDirection` constructor, found{indentExpr e}"

def readComparison (e : Expr) : MetaM ComparisonEntry := asking do
  let e ← readWhnf e
  if e.isAppOfArity ``BlindComparison.records 6 then
    let args ← ctorArgs e ``BlindComparison.records 6
    let blind ← constantOf? args[2]
    let fwd ← readDirection args[3]
    let bwd ← readDirection args[4]
    return .records blind fwd bwd
  else if e.isAppOfArity ``BlindComparison.cases 6 then
    let args ← ctorArgs e ``BlindComparison.cases 6
    let theorems ← (← listElems args[2]).mapM citedOf
    let reason ← try strLit args[3] catch err =>
      throwError "the reason for a concrete-cases comparison is not read as a string literal: \
        {err.toMessageData}"
    return .cases theorems.toList reason
  else
    throwError "expected `LeanIntent.BlindComparison.records` or `LeanIntent.BlindComparison.cases`, \
      found{indentExpr e}"

def deliverableEntryOf (c : Implementation.Constant) : MetaM DeliverableEntry := asking do
  let e ← readWhnf (← Confirmation.Read.constOf c.name)
  let record :=
    if e.isAppOfArity ``Deliverable.mk 5 then
      let args := e.getAppArgs
      if h : 1 < args.size then constOf? args[1] else none
    else none
  return ⟨c.module, c.name, record⟩

def implEntryOf (c : Implementation.Constant) : MetaM ImplEntry := asking do
  let t ← readWhnf (← getConstInfo c.name).type
  let deliverable := (kindOf? t).bind fun k => constOf? k.deliverable
  return ⟨c.module, c.name, deliverable⟩

def entryOf (decl : Implementation.Constant) : MetaM Entry := asking do
  let t ← readWhnf (← getConstInfo decl.name).type
  let .app (.app (.const ``Required _) _) d := t
    | throwError "the type of {decl.name} is not `LeanIntent.Required` applied to a deliverable"
  let args ← ctorArgs (← Confirmation.Read.constOf decl.name) ``Required.mk 10
  let o2 ← citedProof args[2]
  let o2Run ← readO2Run args[3]
  let o3 ← citedProof args[4]
  let o4 ← citedProof args[5]
  let o5 ← citedProof args[7]
  let comparison ← readComparison args[8]
  let additional ← (← listElems args[9]).mapM citedOf
  return ⟨decl.name, decl.module, constOf? d, o2, o2Run, o3, o4, o5, comparison, additional.toList⟩

def modulePackageOf (m : Name) : MetaM (Option PkgId) := asking do
  let env ← getEnv
  match env.getModuleIdx? m with
  | some idx =>
    unless idx.toNat < env.header.moduleData.size do
      throwError "the environment holds no module data for {m} (index {idx.toNat})"
    return env.getModulePackageByIdx? idx
  | none =>
    if m == env.mainModule then
      return env.getModulePackage?
    else
      throwError "the module {m}, which the build lists, is not imported here, so what it declares \
        cannot be read"

def declaredInPackage (heads : Array Name) (projectPkg : Option PkgId := none) :
    MetaM (Array (Packaged Implementation.Constant × Name)) := asking do
  let env ← getEnv
  let read (ci : ConstantInfo) := ci matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _
  let mut candidates : Array (Option PkgId × Name × ConstantInfo) := #[]
  for h : i in [0:env.header.moduleData.size] do
    let some m := Confirmation.Read.moduleName? env.header i
      | throwError "the environment names no module of index {i}, whose declarations it holds"
    let modPkg := env.getModulePackageByIdx? i
    if inProjectPackage projectPkg modPkg then
      for ci in env.header.moduleData[i].constants do
        if read ci then candidates := candidates.push (modPkg, m, ci)
  let mainPkg := env.getModulePackage?
  if inProjectPackage projectPkg mainPkg then
    candidates := env.constants.map₂.foldl (init := candidates) fun acc _ ci =>
      if read ci then acc.push (mainPkg, env.mainModule, ci) else acc
  let mut found : Array (Packaged Implementation.Constant × Name) := #[]
  for (modPkg, m, ci) in candidates do
    if let .const head _ := (← readWhnf ci.type).getAppFn then
      if heads.contains head then
        unless proofSafe ci do
          throwError "{ci.name} is unsafe or partial, so its proofs could prove anything, and it is \
            not read"
        unless (env.find? ci.name).any (sameDeclaration ci) do
          throwError "the module {m} declares {ci.name}, and the environment holds another \
            declaration of that name, so it is not read"
        found := found.push (⟨modPkg, ⟨m, ci.name⟩⟩, head)
  return found.qsort fun a b => Name.lt a.1.value.name b.1.value.name

def declaredAnywhere (heads : Array Name) : MetaM (Array (Implementation.Constant × Name)) := asking do
  return (← declaredInPackage heads none).map fun (c, h) => (c.value, h)

def check (built : Array Name) (projectPkg : Option PkgId := none) : MetaM Report := asking do
  let env ← getEnv
  if env.header.isModule then
    throwError "the required-theorems check reads every declaration of every module imported, and \
      a `module` file need not import everything each module declares, so a value could go \
      unread: run the check from a file that is not a `module` file"
  let builtPkgs ← built.mapM fun m => return (m, ← modulePackageOf m)
  if let .error err := checkBuiltPackages projectPkg builtPkgs.toList then
    throwError "{err.message}"
  let found ← declaredInPackage
    #[``Deliverable, ``Implementation, ``ImplementationVia, ``Required] projectPkg
  let of (head : Name) := found.filterMap fun (c, h) => if h == head then some c else none
  let ds ← (of ``Deliverable).mapM fun c => return ⟨c.package, ← deliverableEntryOf c.value⟩
  let vs ← (found.filterMap fun (c, h) =>
    if isImplHead h then some c else none).mapM fun c => return ⟨c.package, ← implEntryOf c.value⟩
  let rs ← (of ``Required).mapM fun c => return ⟨c.package, ← entryOf c.value⟩
  return reportInPackage projectPkg built.toList ds.toList vs.toList rs.toList

@[expose] def queryModules (out : String) : Except String (Array Name) := do
  let mut mods : Array Name := #[]
  for line in out.splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let json ← Json.parse line
    let .arr items := json
      | throw s!"a line of Lake's output is not a JSON array of module names: {line}"
    for item in items do
      let .str s := item
        | throw s!"an entry of Lake's output is not a module name: {item.compress}"
      match moduleName? s with
      | some n => mods := mods.push n
      | none =>
        throw s!"the module name {s} is not of the form this check reads, which is dots between \
          parts that are each an ASCII letter followed by ASCII letters, digits, `_` or `'`, so it \
          is not read as any module: give the check the build's module names from Lake's own \
          values instead"
  if mods.isEmpty then
    throw "Lake's output lists no module, so no module is known to be built"
  return mods

@[expose] def queryPackage (out : String) : Except String (Option PkgId) := do
  let lines := (out.splitOn "\n").filter fun line => !line.trimAscii.isEmpty
  let [line] := lines
    | if lines.isEmpty then
        throw "Lake's setup output is empty, so the project's package cannot be read"
      else
        throw s!"Lake's setup output holds {lines.length} lines; expected a single module setup \
          JSON object"
  let json ← Json.parse line
  let .obj _ := json
    | throw s!"Lake's setup output is not a JSON object: {line}"
  let modJson ← match json.getObjVal? "name" with
    | .ok v => pure v
    | .error _ => throw "Lake's setup JSON object has no `name` field"
  let .str modStr := modJson
    | throw s!"the `name` field of Lake's setup JSON is not a module name: {modJson.compress}"
  unless (moduleName? modStr).isSome do
    throw s!"the module name {modStr} in Lake's setup JSON is not of the form this check reads, \
      which is dots between parts that are each an ASCII letter followed by ASCII letters, \
      digits, `_` or `'`, so it is not read as any module: give the check the project's package \
      from Lake's own values (`LeanIntent.Required.lakePackageId`) instead"
  match json.getObjVal? "isModule" with
  | .ok (.bool _) => pure ()
  | _ => throw "Lake's setup JSON object has no boolean `isModule` field"
  match json.getObjVal? "importArts" with
  | .ok (.obj _) => pure ()
  | _ => throw "Lake's setup JSON object has no object `importArts` field"
  match json.getObjVal? "package" with
  | .error _ | .ok .null => return none
  | .ok (.str s) =>
    match packageId? s with
    | some id => return some id
    | none =>
      throw s!"the package identifier {s} is not of the form this check reads, which is dots \
        between parts that are each an ASCII letter followed by ASCII letters, digits, `_`, `-` \
        or `'`, so it is not read as any package: give the check the project's package from \
        Lake's own values (`LeanIntent.Required.lakePackageId`) instead"
  | .ok other =>
    throw s!"the `package` field of Lake's setup JSON is not a package identifier string or \
      null: {other.compress}"

end LeanIntent.Required.Read
