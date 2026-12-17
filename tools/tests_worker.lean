module

import Lean

open Lean

namespace TestsWorker

def testsLean : String := "4.37.1"

def git (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd := "git", args }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"git {" ".intercalate args.toList} failed:\n{o.stderr}"
  return o.stdout

def trackedLeanFiles : IO (Array String) := do
  let out ← git #["ls-files", "-z", "--", "*.lean"]
  return ((out.splitOn "\x00").filter (· ≠ "")).toArray

def moduleNames (files : Array String) : IO (Array Name) := do
  let cwd ← IO.currentDir
  files.mapM fun f => moduleNameOfFileName (System.FilePath.mk f) (some cwd)

partial def atoms (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .atom _ val => acc.push val
  | .node _ _ args => args.foldl (fun acc arg => atoms arg acc) acc
  | _ => acc

partial def nodes (stx : Syntax) (acc : Array Syntax) : Array Syntax :=
  match stx with
  | .node _ _ args => args.foldl (fun acc arg => nodes arg acc) (acc.push stx)
  | _ => acc

partial def syntaxKinds (stx : Syntax) (acc : Std.HashSet Name) : Std.HashSet Name :=
  match stx with
  | .node _ k args => args.foldl (fun acc arg => syntaxKinds arg acc) (acc.insert k)
  | _ => acc.insert stx.getKind

partial def treeEnvs (t : Elab.InfoTree) (acc : Array Environment) : Array Environment :=
  match t with
  | .context (.commandCtx cci) child => treeEnvs child (acc.push cci.env)
  | .context _ child => treeEnvs child acc
  | .node _ cs => cs.foldl (fun a c => treeEnvs c a) acc
  | .hole _ => acc

def hasProjectDispatchCandidate (declared isMacro : Name → Bool) (env : Environment)
    (kind : SyntaxNodeKind) : Bool :=
  let has {γ : Type} (attr : KeyedDeclsAttribute γ) : Bool :=
    (attr.getEntries env kind).any fun entry => declared entry.declName && !isMacro entry.declName
  has Elab.Command.commandElabAttribute ||
    has Elab.Term.termElabAttribute ||
    has Elab.Tactic.tacticElabAttribute ||
    has Elab.Do.doElemElabAttribute ||
    has Elab.Tactic.Try.tryTacticElabAttribute ||
    has Elab.Tactic.Grind.grindTacElabAttribute ||
    has Elab.Tactic.Grind.symSimprocElabAttribute ||
    has Elab.Tactic.Grind.symDischargerElabAttribute ||
    has Elab.Tactic.Grind.symDSimprocElabAttribute ||
    has Elab.Command.inductiveElabAttr ||
    has Elab.Term.Quotation.precheckAttribute ||
    has Elab.Do.controlInfoElemAttribute

def testTokens : List String :=
  ["#eval", "#eval!", "#guard", "#html", "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",
   "test_extern", "native_decide", "postprocess_traces", "#guard_msgs", "#guard_panic",
   "#guard_expr", "#check_simp", "#check_tactic", "#check_tactic_failure"]

def otherTokens : List String :=
  ["#check", "#check_failure", "#check_assertions", "#synth", "#reduce", "#print", "#where",
   "#version", "#exit", "#import_path", "#show_deprecated_modules", "#dump_async_env_state",
   "#discr_tree_key", "#discr_tree_simp_key", "#grind_lint", "#widget", "#time", "#info_trees",
   "#with_exporting", "#v["]

def nativeConfig (n : Syntax) : Bool :=
  let item (kinds : List Name) (names : List Name) (m : Syntax) : Bool :=
    kinds.contains m.getKind && m[1].isIdent && names.contains m[1].getId.eraseMacroScopes
  let vals := [``Parser.Term.valConfigItem, ``Parser.Tactic.valConfigItem]
  item ([``Parser.Term.posConfigItem, ``Parser.Tactic.posConfigItem] ++ vals) [`native] n ||
    (n.getKind == ``Parser.Tactic.decide && (nodes n #[]).any (item vals [`config]))

def nameKey : Name → String
  | .anonymous => "_"
  | .str p s => nameKey p ++ "." ++ s.quote
  | .num p k => nameKey p ++ "." ++ toString k

partial def syntaxKey : Syntax → String
  | .missing => "?"
  | .atom _ val => val.quote
  | .ident _ _ n _ => "`" ++ nameKey n
  | .node _ k args => "(" ++ nameKey k ++ args.foldl (fun acc a => acc ++ " " ++ syntaxKey a) "" ++ ")"

unsafe def elaborate (path file : String) (mod : Name) (opts : Options) (so : String) :
    IO (Environment × Elab.IncrementalState) := do
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let fail (messages : MessageLog) : IO (Environment × Elab.IncrementalState) := do
    let shown ← messages.toList.mapM (·.toString)
    throw <| IO.userError s!"{path}: Lean could not elaborate it, {so}:\n{String.join shown}"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  enableInitializersExecution
  let (env, messages) ← Elab.processHeader header opts messages inputCtx (mainModule := mod)
  if messages.hasErrors then
    return ← fail messages
  let headerEnv := env
  let state := Elab.Command.mkState env messages opts
  let state := { state with infoState := { state.infoState with enabled := true } }
  let s ← Elab.IO.processCommandsIncrementally inputCtx parserState state none
  if s.commandState.messages.hasErrors then
    return ← fail s.commandState.messages
  return (headerEnv, s)

unsafe def testsOfModule (path file : String) (mod : Name) (mods : Array Name)
    (out : System.FilePath) : IO (Array String) := do
  let opts := ({} : Options).setBool `Elab.async false
  let (headerEnv, s) ← elaborate path file mod opts "so its tests cannot be read"
  if s.commandState.messages.reportedPlusUnreported.any (·.data.hasTag (· == `hasSorry)) then
    throw <| IO.userError s!"{path}: cannot inspect tests of a file using `sorry` or `debug.byAsSorry`"
  let env := s.commandState.env
  let modIdxs : Std.HashSet ModuleIdx := mods.foldl (init := {}) fun s m =>
    match env.getModuleIdx? m with
    | some idx => s.insert idx
    | none => s
  let declared (c : Name) : Bool :=
    match env.constants.map₁.findConstModIdxCached? c with
    | some idx => modIdxs.contains idx
    | none => env.contains c
  let isMacro (c : Name) : Bool := (env.find? c).any (·.type.isConstOf ``Macro)
  let mut snap := s.initialSnap
  let mut prevEnv := headerEnv
  let mut seen : Std.HashMap String Nat := {}
  let mut tests : Array String := #[]
  repeat
    let cmd := snap.stx
    let key := syntaxKey cmd
    let k := seen.getD key 0 + 1
    seen := seen.insert key k
    let cmdEnv := snap.elabSnap.resultSnap.get.cmdState.env
    let trees := snap.elabSnap.infoTreeSnap.get.infoTree?.toList
    let (syntaxes, elaborators, sawByAsSorry) := trees.foldl (init := (#[cmd], #[], false))
      fun acc tree => tree.foldInfo (init := acc) fun _ info (ss, es, byAsSorry) =>
        match info with
        | .ofCommandInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofTermInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofPartialTermInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofDelabTermInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofTacticInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofChoiceInfo i => (ss.push i.stx, es.push i.elaborator, byAsSorry)
        | .ofChoiceResolutionInfo i => (ss.push i.stx, es, byAsSorry)
        | .ofMacroExpansionInfo i => ((ss.push i.stx).push i.output, es, byAsSorry)
        | .ofOptionInfo i => (ss, es, byAsSorry || i.optionName == `debug.byAsSorry)
        | _ => (ss, es, byAsSorry)
    if sawByAsSorry then
      throw <| IO.userError s!"{path}: cannot inspect tests when `debug.byAsSorry` is configured"
    let tokens := syntaxes.foldl (fun acc stx => atoms stx acc) #[]
    for a in tokens do
      if let '#' :: c :: _ := a.toList then
        unless !c.isAlpha || testTokens.contains a || otherTokens.contains a do
          throw <| IO.userError s!"{path}: the command token {a} is neither a test's nor another's that the listing knows"
    let kinds := syntaxes.foldl (fun acc stx => syntaxKinds stx acc) {}
    let envs := trees.foldl (fun acc t => treeEnvs t acc) #[prevEnv, cmdEnv]
    let hasCandidate := envs.any fun e =>
      kinds.fold (init := false) fun hit kind =>
        hit || hasProjectDispatchCandidate declared isMacro e kind
    if tokens.any testTokens.contains ||
        (syntaxes.foldl (fun acc stx => nodes stx acc) #[]).any nativeConfig ||
        elaborators.any (fun e => declared e && !isMacro e) ||
        hasCandidate then
      tests := tests.push s!"{path.quote} {k} {key}"
    prevEnv := cmdEnv
    match snap.nextCmdSnap? with
    | some next => snap := next.get
    | none => break
  let olean := modToFilePath out mod "olean"
  if let some dir := olean.parent then IO.FS.createDirAll dir
  writeModule env olean
  return tests

def moduleTestsFile (out : System.FilePath) (mod : Name) : System.FilePath :=
  modToFilePath out mod "tests"

unsafe def moduleTests (file out : String) : IO Unit := do
  unless Lean.versionString == testsLean do
    throw <| IO.userError s!"the tests are read for Lean {testsLean}, not Lean {Lean.versionString}, which runs here: read testTokens, otherTokens and nativeConfig again from its elaborators"
  let files ← trackedLeanFiles
  let mods ← moduleNames files
  let some mod := (files.zip mods).find? (·.1 == file) |>.map (·.2)
    | throw <| IO.userError s!"{file} is not a Lean file Git's index lists here"
  let pre := (← git #["rev-parse", "--show-prefix"]).trimAscii.toString
  initSearchPath (← findSysroot) [out]
  let tests ← testsOfModule (pre ++ file) file mod mods out
  IO.FS.writeFile (moduleTestsFile out mod) (String.join (tests.toList.map (· ++ "\n")))

end TestsWorker

public unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [file, out] =>
    TestsWorker.moduleTests file out
    return 0
  | _ =>
    throw <| IO.userError "usage: tools/tests_worker.lean <file> <out>"
