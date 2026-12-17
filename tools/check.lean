module

import Lean
import Lake
import Lake.Load.Package
import Std.Internal.UV.System
meta import Lake
meta import Lake.Load.Package

open Lean

namespace Check

structure Rejection where
  rule : String
  message : String

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def noCommentsPinFile : String := "tools/no-comments.pin"

def noCommentsConfigFile : String := ".no-comments.json"

def noCommentsRatchetFile : String := "tools/comment-ratchet.json"

def regulaPinFile : String := "tools/regula.pin"

def regulaAllowFile : String := ".regula-allow.json"

def regulaRepoUrl : String := "https://github.com/rbeauchamp/regula.git"

def regulaProfile : String := "standard-logical"

def run (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd, args }
  return (out.exitCode, out.stdout ++ out.stderr)

def git (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd := "git", args }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"git {" ".intercalate args.toList} failed:\n{o.stderr}"
  return o.stdout

def trackedLeanFiles : IO (Array String) := do
  let out ← git #["ls-files", "-z", "--", "*.lean"]
  return ((out.splitOn "\x00").filter (· ≠ "")).toArray

def cliLibName : Name := `LeanIntentCLI

def cliExeName : Name := `«lean-intent»

def cliExeRoot : Name := `LeanIntentCLI.Main

def isToolFile (file : String) : Bool := file.startsWith "tools/"

def isCliFile (file : String) : Bool := file.startsWith "LeanIntentCLI/"

def libraryFiles : IO (Array String) :=
  return (← trackedLeanFiles).filter fun f => !isToolFile f && !isCliFile f

def cliFiles : IO (Array String) :=
  return (← trackedLeanFiles).filter isCliFile

def toolFiles : IO (Array String) :=
  return (← trackedLeanFiles).filter isToolFile

def moduleNames (files : Array String) : IO (Array Name) := do
  let cwd ← IO.currentDir
  files.mapM fun f => moduleNameOfFileName (System.FilePath.mk f) (some cwd)

def loadConfig : IO Lake.Package := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let some lake := lake? | throw <| IO.userError "Lake found no Lake installation"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok env => pure env
    | .error e => throw <| IO.userError e
  let wsDir ← IO.currentDir
  let some pkg ← (Lake.loadPackage
      { lakeEnv, wsDir, relConfigFile := "lakefile.toml", configLang? := some .toml }).toBaseIO
    | throw <| IO.userError "Lake could not load lakefile.toml"
  return pkg

def allowedLeanOptions : List Name :=
  [`warningAsError, `autoImplicit, `relaxedAutoImplicit,
   `linter.redundantVisibility, `linter.extra.unreachableTactic,
   `linter.extra.unnecessarySeqFocus, `linter.extra.dupNamespace,
   `linter.omit, `linter.unusedVariables.analyzeTactics]

def extraKeys (path : String) (allowed : List Name) (t : Lake.Toml.Table) : Array String :=
  t.items.filterMap fun (k, _) => if allowed.contains k then none else some s!"{path}{k}"

partial def leanOptionExtraKeys (pref : Name) (t : Lake.Toml.Table) : Array String := Id.run do
  let mut extra : Array String := #[]
  for (k, v) in t.items do
    let full := pref ++ k
    match v with
    | .table _ sub =>
      if sub.items.isEmpty then
        extra := extra.push s!"leanOptions.{full}, which is an empty table"
      else
        extra := extra ++ leanOptionExtraKeys full sub
    | _ =>
      unless allowedLeanOptions.contains full do
        extra := extra.push s!"leanOptions.{full}"
  return extra

def configExtraKeys (t : Lake.Toml.Table) : Array String := Id.run do
  let mut extra := extraKeys "" [`name, `defaultTargets, `leanOptions, `lean_lib, `lean_exe] t
  for (k, v) in t.items do
    if k == `leanOptions then
      match v with
      | .table _ o => extra := extra ++ leanOptionExtraKeys .anonymous o
      | _ => extra := extra.push "leanOptions, which is not a table"
    else if k == `lean_lib then
      match v with
      | .array _ vs =>
        for target in vs do
          match target with
          | .table _ t => extra := extra ++ extraKeys "lean_lib." [`name, `roots, `globs] t
          | _ => extra := extra.push "lean_lib, an entry of which is not a table"
      | _ => extra := extra.push "lean_lib, which is not an array of tables"
    else if k == `lean_exe then
      match v with
      | .array _ vs =>
        for target in vs do
          match target with
          | .table _ t =>
            extra := extra ++ extraKeys "lean_exe." [`name, `root, `supportInterpreter] t
          | _ => extra := extra.push "lean_exe, an entry of which is not a table"
      | _ => extra := extra.push "lean_exe, which is not an array of tables"
  return extra

def checkConfig : IO (Array Rejection) := do
  let reject (message : String) : Rejection := { rule := "LAKE-CONFIG", message }
  let mut errs : Array Rejection := #[]
  if ← System.FilePath.pathExists "lakefile.lean" then
    errs := errs.push (reject "lakefile.lean exists, and Lake would configure the project by running it instead of reading lakefile.toml")
  let input ← IO.FS.readFile "lakefile.toml"
  let table ← match ← (Lake.Toml.loadToml (Parser.mkInputContext input "lakefile.toml")).toBaseIO with
    | .ok t => pure t
    | .error log => throw <| IO.userError s!"Lake's TOML parser could not read lakefile.toml:\n{← log.toList.mapM (·.toString)}"
  for k in configExtraKeys table do
    errs := errs.push (reject s!"lakefile.toml sets {k}, which is not among the keys this rule allows")
  return errs

def hasDuplicateNames (xs : Array Name) : Bool := Id.run do
  let mut seen : Std.HashSet Name := {}
  for x in xs do
    if seen.contains x then
      return true
    seen := seen.insert x
  return false

def checkModules (pkg : Lake.Package) (libFiles : Array String) (libMods : Array Name)
    (cliFiles : Array String) (cliMods : Array Name) :
    IO (Array Rejection) := do
  let reject (message : String) : Rejection := { rule := "LEAN-BUILD", message }
  let mut errs : Array Rejection := #[]
  if hasDuplicateNames (libMods ++ cliMods) then
    errs := errs.push (reject "Git's index maps multiple tracked Lean files to the same module name")
  let mut selected : Array Name := #[]
  let mut cliSelected : Array Name := #[]
  let mut hasCliLib := false
  for lib in pkg.leanLibs do
    let libMods' := (← lib.getModuleArray).map (·.name)
    if libMods'.isEmpty then
      errs := errs.push (reject s!"the library target {lib.name} selects no module")
    if lib.name == cliLibName then
      hasCliLib := true
      if pkg.defaultTargets.contains lib.name then
        errs := errs.push (reject s!"CLI library target {lib.name} must not appear in lakefile.toml defaultTargets")
      cliSelected := cliSelected ++ libMods'
    else
      unless pkg.defaultTargets.contains lib.name do
        errs := errs.push (reject s!"the library target {lib.name} is omitted from lakefile.toml defaultTargets")
      selected := selected ++ libMods'
  unless hasCliLib do
    errs := errs.push (reject s!"lakefile.toml omits the CLI library target {cliLibName}")
  if cliFiles.isEmpty then
    errs := errs.push (reject "Git's index lists no Lean file under LeanIntentCLI/")
  if hasDuplicateNames pkg.defaultTargets then
    errs := errs.push (reject "lakefile.toml defaultTargets contains duplicate targets")
  for t in pkg.defaultTargets do
    unless pkg.leanLibs.any (fun l => l.name == t && l.name != cliLibName) do
      errs := errs.push (reject s!"lakefile.toml defaultTargets names {t}, which is not a pure library target")
  if hasDuplicateNames (selected ++ cliSelected) then
    errs := errs.push (reject "lakefile.toml library targets select duplicate modules")
  for (f, m) in libFiles.zip libMods do
    unless selected.contains m do
      errs := errs.push (reject s!"{f}, a library file Git's index lists, is the module {m}, which no pure library target selects, so a build of the targets does not build it")
  for m in selected do
    unless libMods.contains m do
      errs := errs.push (reject s!"a pure library target selects the module {m}, whose file Git's index does not list, so these rules do not build or audit it")
  for (f, m) in cliFiles.zip cliMods do
    unless cliSelected.contains m do
      errs := errs.push (reject s!"{f}, a CLI file Git's index lists, is the module {m}, which {cliLibName} does not select")
  for m in cliSelected do
    unless cliMods.contains m do
      errs := errs.push (reject s!"{cliLibName} selects the module {m}, whose file Git's index does not list under LeanIntentCLI/")
  let exes := pkg.targetDecls.filterMap fun t =>
    t.leanExeConfig?.map fun cfg => (t.name, cfg.root, cfg.supportInterpreter)
  match exes.toList with
  | [(name, root, supportInterp)] =>
    unless name == cliExeName && root == cliExeRoot && supportInterp do
      errs := errs.push { rule := "LAKE-CONFIG", message :=
        s!"lakefile.toml lean_exe must be only {cliExeName} with root {cliExeRoot} and supportInterpreter = true" }
  | _ =>
    errs := errs.push { rule := "LAKE-CONFIG", message :=
      s!"lakefile.toml must declare exactly one lean_exe ({cliExeName}), found {exes.size}" }
  return errs

def readHeaders (files : Array String) : IO (Array Elab.HeaderSyntax) :=
  files.mapM fun (f : String) => do
    let input ← IO.FS.readFile f
    let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext input f)
    if messages.hasErrors then
      throw <| IO.userError s!"{f}: Lean's parser could not read its header"
    return header

def checkModuleFiles (files : Array String) (headers : Array Elab.HeaderSyntax) : Array Rejection := Id.run do
  let mut errs : Array Rejection := #[]
  for (f, header) in files.zip headers do
    unless Elab.HeaderSyntax.isModule header do
      errs := errs.push { rule := "LEAN-MODULE", message :=
        s!"{f} is not a `module` file: its header does not begin with `module`" }
  return errs

def build (files : Array String) : IO (Array Rejection) := do
  let (code, out) ← run "lake" (#["build", "--wfail"] ++ files)
  unless code == 0 do
    return #[{ rule := "LEAN-BUILD", message :=
      s!"lake build --wfail of the repository's Lean files failed; a file that is not a module of the workspace is an unknown target:\n{out}" }]
  let (exeCode, exeOut) ← run "lake" #["build", "--wfail", cliExeName.toString]
  if exeCode == 0 then
    return #[]
  return #[{ rule := "LEAN-BUILD", message :=
    s!"lake build --wfail {cliExeName} failed:\n{exeOut}" }]

def checkCodes (libDir : System.FilePath) (mods : Array Name) : IO (Array Rejection) := do
  let args := #["--run", "tools/codes.lean"] ++ mods.map (·.toString)
  let o ← IO.Process.output { cmd := "lean", args, env := #[("LEAN_PATH", some libDir.toString)] }
  match o.exitCode with
  | 0 => return #[]
  | 1 =>
    let lines := ((o.stdout.splitOn "\n").filter (· ≠ "")).toArray
    if lines.isEmpty then
      return #[{ rule := "CODES", message :=
        s!"tools/codes.lean exited with status 1 and printed no reason; its standard error:\n{o.stderr}" }]
    return lines.map fun l => { rule := "CODES", message := l }
  | c => throw <| IO.userError s!"tools/codes.lean could not run (status {c}):\n{o.stdout}{o.stderr}"

def axiomsOf (env : Environment) (c : Name) : IO (Array Name) :=
  (collectAxioms c : CoreM (Array Name)).toIO' { fileName := "<check>", fileMap := default } { env }

def isLakeRuntimeAxiom (env : Environment) (a : Name) : Bool :=
  match env.getModuleIdxFor? a with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => m.getRoot == `Lake
    | none => false
  | none => false

def auditConstant (env : Environment) (mod : Name) (c : Name) (ci : ConstantInfo) :
    IO (Array Rejection) := do
  let mut errs : Array Rejection := #[]
  let reject (what : String) : Rejection := { rule := "AXIOMS", message := s!"{mod}: {c} {what}" }
  if ci matches .axiomInfo _ then
    errs := errs.push (reject "is an axiom declared by a library module")
  let allowLake := mod == cliExeRoot && !(ci matches .thmInfo _)
  for a in ← axiomsOf env c do
    unless allowedAxioms.contains a || (allowLake && isLakeRuntimeAxiom env a) do
      errs := errs.push (reject s!"rests on the axiom {a}")
  return errs

def testsLean : String := "4.37.1"

def testsWorkerFile : String := "tools/tests_worker.lean"

def testsMaxJobs : Nat := 3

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

def importsOf (file : String) : IO (Array Name) := do
  let input ← IO.FS.readFile file
  let (header, _, messages) ← Parser.parseHeader (Parser.mkInputContext input file)
  if messages.hasErrors then
    throw <| IO.userError s!"{file}: Lean's parser could not read its header"
  return (Elab.headerToImports header).map (·.module)

partial def importOrder (n : Nat) (deps : Nat → Array Nat) : Option (Array Nat) :=
  let rec go (done : Array Nat) : Option (Array Nat) :=
    if done.size == n then some done
    else match (List.range n).find? fun i => !done.contains i && (deps i).all done.contains with
      | some i => go (done.push i)
      | none => none
  go #[]

def readyTasks (order : Array Nat) (deps : Array (Array Nat)) (launched done : Array Bool)
    (slots : Nat) : Array Nat :=
  go order.toList #[]
where
  go : List Nat → Array Nat → Array Nat
    | [], picked => picked
    | i :: rest, picked =>
      if picked.size >= slots then picked
      else if !launched.getD i true && (deps.getD i #[]).all (fun d => done.getD d false) then
        go rest (picked.push i)
      else
        go rest picked

theorem readyTasks_go_size_le (deps : Array (Array Nat)) (launched done : Array Bool)
    (slots : Nat) :
    ∀ (xs : List Nat) (picked : Array Nat),
      picked.size ≤ slots →
      (readyTasks.go deps launched done slots xs picked).size ≤ slots
  | [], _, hp => hp
  | i :: rest, picked, hp => by
    unfold readyTasks.go
    split
    · exact hp
    · split
      · rename_i hlt _
        exact readyTasks_go_size_le deps launched done slots rest (picked.push i) (by simp; omega)
      · exact readyTasks_go_size_le deps launched done slots rest picked hp

theorem readyTasks_size_le (order : Array Nat) (deps : Array (Array Nat))
    (launched done : Array Bool) (slots : Nat) :
    (readyTasks order deps launched done slots).size ≤ slots :=
  readyTasks_go_size_le deps launched done slots order.toList #[] (Nat.zero_le slots)

theorem readyTasks_go_mem (deps : Array (Array Nat)) (launched done : Array Bool)
    (slots : Nat) :
    ∀ (xs : List Nat) (picked : Array Nat) (x : Nat),
      x ∈ (readyTasks.go deps launched done slots xs picked).toList →
      x ∈ picked.toList ∨
        (x ∈ xs ∧ launched.getD x true = false ∧
          ∀ d ∈ (deps.getD x #[]).toList, done.getD d false = true)
  | [], _, _, hx => .inl hx
  | i :: rest, picked, x, hx => by
    unfold readyTasks.go at hx
    split at hx
    · exact .inl hx
    · split at hx
      · rename_i _ hcond
        rcases readyTasks_go_mem deps launched done slots rest (picked.push i) x hx with hmem | ⟨hr, hl, hd⟩
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hp | rfl
          · exact .inl hp
          · simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true_iff_forall_mem] at hcond
            exact .inr ⟨List.mem_cons_self, hcond.1, fun d hd => hcond.2 d (Array.mem_def.mpr hd)⟩
        · exact .inr ⟨List.mem_cons_of_mem i hr, hl, hd⟩
      · rcases readyTasks_go_mem deps launched done slots rest picked x hx with hp | ⟨hr, hl, hd⟩
        · exact .inl hp
        · exact .inr ⟨List.mem_cons_of_mem i hr, hl, hd⟩

theorem readyTasks_mem_spec (order : Array Nat) (deps : Array (Array Nat))
    (launched done : Array Bool) (slots x : Nat)
    (hx : x ∈ (readyTasks order deps launched done slots).toList) :
    x ∈ order.toList ∧ launched.getD x true = false ∧
      ∀ d ∈ (deps.getD x #[]).toList, done.getD d false = true := by
  rcases readyTasks_go_mem deps launched done slots order.toList #[] x hx with h | h
  · simp at h
  · exact h

theorem readyTasks_go_nodup (deps : Array (Array Nat)) (launched done : Array Bool)
    (slots : Nat) :
    ∀ (xs : List Nat) (picked : Array Nat),
      xs.Nodup → picked.toList.Nodup → (∀ y ∈ picked.toList, y ∉ xs) →
      (readyTasks.go deps launched done slots xs picked).toList.Nodup
  | [], _, _, hp, _ => hp
  | i :: rest, picked, hxs, hp, hdisj => by
    have ⟨hni, hrest⟩ := List.nodup_cons.mp hxs
    unfold readyTasks.go
    split
    · exact hp
    · split
      · apply readyTasks_go_nodup deps launched done slots rest (picked.push i) hrest
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hp, by simp, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          intro heq
          subst heq
          exact hdisj a ha List.mem_cons_self
        · intro y hy
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact fun hr => hdisj y hy (List.mem_cons_of_mem i hr)
          · exact hni
      · exact readyTasks_go_nodup deps launched done slots rest picked hrest hp
          (fun y hy hr => hdisj y hy (List.mem_cons_of_mem i hr))

theorem readyTasks_nodup (order : Array Nat) (deps : Array (Array Nat))
    (launched done : Array Bool) (slots : Nat) (hnd : order.toList.Nodup) :
    (readyTasks order deps launched done slots).toList.Nodup :=
  readyTasks_go_nodup deps launched done slots order.toList #[] hnd List.nodup_nil (by simp)

def moduleTestsFile (out : System.FilePath) (mod : Name) : System.FilePath :=
  modToFilePath out mod "tests"

def runSelf (args : Array String) (cwd : Option System.FilePath := none) : IO (Array String) := do
  let top := System.FilePath.mk (← git #["rev-parse", "--show-toplevel"]).trimAscii.toString
  let script := top / "tools" / "check.lean"
  let o ← IO.Process.output { cmd := "lean", args := #["--run", script.toString] ++ args, cwd }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"lean --run tools/check.lean {" ".intercalate args.toList} exited with status {o.exitCode}:\n{o.stderr}{o.stdout}"
  return ((o.stdout.splitOn "\n").filter (· ≠ "")).toArray

def compileTestsWorker (lean : Lake.LeanInstall) (top binDir : System.FilePath) :
    IO System.FilePath := do
  let workerSrc := top / testsWorkerFile
  let workerC := binDir / "tests_worker.c"
  let workerExe := (binDir / "tests_worker").addExtension System.FilePath.exeExtension
  let cOut ← IO.Process.output {
    cmd := lean.lean.toString
    args := #["-R", top.toString, "-DwarningAsError=true", "-c", workerC.toString, workerSrc.toString]
    env := #[("LEAN_SYSROOT", some lean.sysroot.toString), ("LEAN_PATH", none)]
  }
  unless cOut.exitCode == 0 do
    throw <| IO.userError s!"compiling {testsWorkerFile} failed (status {cOut.exitCode}):\n{cOut.stderr}{cOut.stdout}"
  let rpathArgs : Array String :=
    if System.Platform.isWindows then #[]
    else #[
      "-rdynamic",
      "-Xlinker", "-rpath", "-Xlinker", lean.leanLibDir.toString,
      "-Xlinker", "-rpath", "-Xlinker", lean.systemLibDir.toString
    ]
  let linkArgs := #["-leanshared", "-O2"] ++ rpathArgs ++ #[
    "-o", workerExe.toString,
    workerC.toString,
    "-L", lean.leanLibDir.toString,
    "-lleanshared", "-lleanshared_2", "-lleanshared_1", "-lInit_shared"
  ]
  let lOut ← IO.Process.output {
    cmd := lean.leanc.toString
    args := linkArgs
    env := #[("LEAN_SYSROOT", some lean.sysroot.toString)]
  }
  unless lOut.exitCode == 0 do
    throw <| IO.userError s!"linking {testsWorkerFile} failed (status {lOut.exitCode}):\n{lOut.stderr}{lOut.stdout}"
  return workerExe

def workerEnv (lean : Lake.LeanInstall) : IO (Array (String × Option String)) := do
  let existing ← Lake.getSearchPath Lake.sharedLibPathEnvVar
  let libPath := System.SearchPath.toString (lean.sharedLibPath ++ existing)
  return #[
    ("LEAN_SYSROOT", some lean.sysroot.toString),
    (Lake.sharedLibPathEnvVar, some libPath)
  ]

structure RunningWorker where
  idx : Nat
  file : String
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  stdoutTask : Task (Except IO.Error String)
  stderrTask : Task (Except IO.Error String)

def runTestWorkers (lean : Lake.LeanInstall) (workerExe : System.FilePath)
    (files : Array String) (mods : Array Name) (deps : Array (Array Nat))
    (order : Array Nat) (modsDir : System.FilePath) : IO Unit := do
  for m in mods do
    if let some dir := (modToFilePath modsDir m "olean").parent then
      IO.FS.createDirAll dir
  let env ← workerEnv lean
  let n := files.size
  let runningRef ← IO.mkRef (#[] : Array RunningWorker)
  try
    let mut launched := Array.replicate n false
    let mut done := Array.replicate n false
    let mut doneCount := 0
    while doneCount < n do
      let curRunning ← runningRef.get
      if curRunning.size < testsMaxJobs then
        let toLaunch := readyTasks order deps launched done (testsMaxJobs - curRunning.size)
        for i in toLaunch do
          launched := launched.set! i true
          let child ← IO.Process.spawn {
            cmd := workerExe.toString
            args := #[files[i]!, modsDir.toString]
            env
            stdin := .null
            stdout := .piped
            stderr := .piped
          }
          let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
          let stderrTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
          runningRef.modify (·.push { idx := i, file := files[i]!, child, stdoutTask, stderrTask })
      let active ← runningRef.get
      if active.isEmpty then
        throw <| IO.userError "internal error: no runnable test worker remaining before completion"
      let mut stillRunning : Array RunningWorker := #[]
      let mut finished : Array (RunningWorker × UInt32) := #[]
      for w in active do
        match ← w.child.tryWait with
        | some code => finished := finished.push (w, code)
        | none => stillRunning := stillRunning.push w
      runningRef.set stillRunning
      if finished.isEmpty then
        IO.sleep 10
      else
        let mut collected : Array (RunningWorker × UInt32 × String × String) := #[]
        for (w, code) in finished do
          let stdout := match w.stdoutTask.get with
            | .ok s => s
            | .error e => s!"<stdout read error: {e}>\n"
          let stderr := match w.stderrTask.get with
            | .ok s => s
            | .error e => s!"<stderr read error: {e}>\n"
          collected := collected.push (w, code, stdout, stderr)
        for (w, code, stdout, stderr) in collected do
          unless code == 0 do
            throw <| IO.userError s!"{testsWorkerFile} {w.file} exited with status {code}:\n{stderr}{stdout}"
          done := done.set! w.idx true
          doneCount := doneCount + 1
  finally
    let remaining ← runningRef.get
    for w in remaining do
      try w.child.kill catch _ => pure ()
    for w in remaining do
      try discard w.child.wait catch _ => pure ()
      try discard w.stdoutTask.get catch _ => pure ()
      try discard w.stderrTask.get catch _ => pure ()

def projectTests : IO (Array String) := do
  unless Lean.versionString == testsLean do
    throw <| IO.userError s!"the tests are read for Lean {testsLean}, not Lean {Lean.versionString}, which runs here: read testTokens, otherTokens and nativeConfig again from its elaborators"
  let files ← trackedLeanFiles
  if files.isEmpty then
    throw <| IO.userError "the project tracks no Lean file"
  let mods ← moduleNames files
  if hasDuplicateNames mods then
    throw <| IO.userError "Git's index maps multiple tracked Lean files to the same module name"
  let deps ← files.mapM fun f => return (← importsOf f).filterMap fun m => mods.findIdx? (· == m)
  let some order := importOrder files.size (deps[·]!)
    | throw <| IO.userError "the imports of the project's Lean files form a cycle"
  let top ← IO.FS.realPath (System.FilePath.mk (← git #["rev-parse", "--show-toplevel"]).trimAscii.toString)
  let (_, lean?, _) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let rawOut ← IO.FS.createTempDir
  try
    let out ← IO.FS.realPath rawOut
    let binDir := out / "bin"
    let modsDir := out / "mods"
    IO.FS.createDir binDir
    IO.FS.createDir modsDir
    let workerExe ← compileTestsWorker lean top binDir
    runTestWorkers lean workerExe files mods deps order modsDir
    let mut tests : Array String := #[]
    for i in order do
      tests := tests ++ (← IO.FS.lines (moduleTestsFile modsDir mods[i]!))
    let pkg ← loadConfig
    unless pkg.testDriver.isEmpty do
      let pre := (← git #["rev-parse", "--show-prefix"]).trimAscii.toString
      tests := tests.push s!"{(pre ++ "lakefile.toml").quote} testDriver {pkg.testDriver.quote}"
    return tests
  finally
    IO.FS.removeDirAll rawOut

def boundQueries : List (Name × String) :=
  [(``IO.Process.spawn, "lean_io_process_spawn"), (``IO.appPath, "lean_io_app_path"),
   (``IO.currentDir, "lean_io_current_dir"),
   (``IO.Process.getCurrentDir, "lean_io_process_get_current_dir"),
   (``IO.getEnv, "lean_io_getenv"),
   (``Std.Internal.UV.System.exePath, "lean_uv_exepath"),
   (``Std.Internal.UV.System.cwd, "lean_uv_cwd"),
   (``Std.Internal.UV.System.osGetenv, "lean_uv_os_getenv"),
   (``Std.Internal.UV.System.osEnviron, "lean_uv_os_environ"),
   (``Std.Internal.UV.System.osHomedir, "lean_uv_os_homedir"),
   (``Std.Internal.UV.System.osTmpdir, "lean_uv_os_tmpdir"),
   (``Std.Internal.UV.System.osGetPasswd, "lean_uv_os_get_passwd"),
   (``Std.Internal.UV.System.osGetHostname, "lean_uv_os_gethostname"),
   (``Std.Internal.UV.System.osUname, "lean_uv_os_uname")]

def processQueries : List String :=
  boundQueries.map (·.2)

def notFollowed : List Name := [`Lean.manualRoot]

def bindsTo (symbol : String) : ExternEntry → Bool
  | .standard _ fn => fn == symbol
  | .inline _ pattern => (pattern.splitOn symbol).length > 1
  | _ => false

def checkProcess (env : Environment) (roots : Array Name) : Array Rejection := Id.run do
  let reject (message : String) : Rejection := { rule := "PROCESS", message }
  let mut errs : Array Rejection := #[]
  unless Lean.versionString == testsLean do
    errs := errs.push <| reject s!"PROCESS checks extern bindings audited for Lean {testsLean}, not Lean {Lean.versionString}, which runs here: read processQueries again from Init and Std.Internal.UV.System extern attributes"
  if roots.isEmpty then
    return errs.push <| reject "the library's modules hold no compiled code"
  for (decl, symbol) in boundQueries do
    let bound := match IR.findEnvDecl env decl with
      | some (.extern _ _ _ data) => data.entries.any (bindsTo symbol)
      | _ => false
    unless bound do
      errs := errs.push <| reject s!"{decl} is not bound to {symbol} under this Lean: read processQueries again from its extern attributes"
  let mut parent : Std.HashMap Name Name := roots.foldl (fun m r => m.insert r r) {}
  let mut queue := roots
  let mut next := 0
  let path (parent : Std.HashMap Name Name) (c : Name) : List Name := Id.run do
    let mut out := [c]
    let mut at' := c
    for _ in [0:parent.size] do
      let p := parent.getD at' at'
      if p == at' then break
      out := p :: out
      at' := p
    return out
  while h : next < queue.size do
    let c := queue[next]
    next := next + 1
    if notFollowed.contains c then continue
    let some decl := IR.findEnvDecl env c
      | errs := errs.push <| reject s!"{path parent c} reaches a declaration with no compiled code to read"
    if let .extern _ _ _ data := decl then
      if data.entries.any (· matches .opaque) then
        errs := errs.push <| reject s!"{path parent c} reaches a declaration whose compiled code is not exported"
      if let some symbol := processQueries.find? fun s => data.entries.any (bindsTo s) then
        errs := errs.push <| reject s!"{path parent c} calls {symbol}"
    for used in IR.collectUsedDecls env [decl] do
      unless parent.contains used do
        parent := parent.insert used c
        queue := queue.push used
  return errs

def isLowerHex (len : Nat) (s : String) : Bool :=
  s.length == len && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def isSha256 (s : String) : Bool :=
  isLowerHex 64 s

def isSha1 (s : String) : Bool :=
  isLowerHex 40 s

def isValidReleaseTag (s : String) : Bool :=
  s.startsWith "v" && s.length > 1 && !s.contains ".." &&
    s.all fun c => c.isAlphanum || c == '.' || c == '-'

def parsePinLines (path raw : String) : Except String (List (String × String)) := do
  if raw.contains '\r' then
    throw s!"{path}: expected LF line endings"
  let lines := if raw.endsWith "\n" then (raw.splitOn "\n").dropLast else raw.splitOn "\n"
  if lines.isEmpty then
    throw s!"{path}: file is empty"
  lines.mapM fun line =>
    match line.splitOn "=" with
    | [k, v] => return (k, v)
    | _ => throw s!"{path}: expected KEY=VALUE line, got {line.quote}"

structure NoCommentsPin where
  version : String
  darwinArm64Sha256 : String
  linuxX86_64Sha256 : String

def parseNoCommentsPin (raw : String) : Except String NoCommentsPin := do
  let mut version? : Option String := none
  let mut darwin? : Option String := none
  let mut linux? : Option String := none
  for (k, v) in ← parsePinLines noCommentsPinFile raw do
    match k with
    | "VERSION" =>
      if version?.isSome then
        throw s!"{noCommentsPinFile}: duplicate VERSION key"
      unless isValidReleaseTag v do
        throw s!"{noCommentsPinFile}: invalid VERSION {v.quote}"
      version? := some v
    | "DARWIN_ARM64_SHA256" =>
      if darwin?.isSome then
        throw s!"{noCommentsPinFile}: duplicate DARWIN_ARM64_SHA256 key"
      unless isSha256 v do
        throw s!"{noCommentsPinFile}: invalid DARWIN_ARM64_SHA256 {v.quote}"
      darwin? := some v
    | "LINUX_X86_64_SHA256" =>
      if linux?.isSome then
        throw s!"{noCommentsPinFile}: duplicate LINUX_X86_64_SHA256 key"
      unless isSha256 v do
        throw s!"{noCommentsPinFile}: invalid LINUX_X86_64_SHA256 {v.quote}"
      linux? := some v
    | _ =>
      throw s!"{noCommentsPinFile}: unknown key {k.quote}"
  let some version := version?
    | throw s!"{noCommentsPinFile}: missing VERSION"
  let some darwinArm64Sha256 := darwin?
    | throw s!"{noCommentsPinFile}: missing DARWIN_ARM64_SHA256"
  let some linuxX86_64Sha256 := linux?
    | throw s!"{noCommentsPinFile}: missing LINUX_X86_64_SHA256"
  return { version, darwinArm64Sha256, linuxX86_64Sha256 }

structure RegulaPin where
  version : String
  commit : String

def parseRegulaPin (raw : String) : Except String RegulaPin := do
  let mut version? : Option String := none
  let mut commit? : Option String := none
  for (k, v) in ← parsePinLines regulaPinFile raw do
    match k with
    | "VERSION" =>
      if version?.isSome then
        throw s!"{regulaPinFile}: duplicate VERSION key"
      unless isValidReleaseTag v do
        throw s!"{regulaPinFile}: invalid VERSION {v.quote}"
      version? := some v
    | "COMMIT" =>
      if commit?.isSome then
        throw s!"{regulaPinFile}: duplicate COMMIT key"
      unless isSha1 v do
        throw s!"{regulaPinFile}: invalid COMMIT {v.quote}"
      commit? := some v
    | _ =>
      throw s!"{regulaPinFile}: unknown key {k.quote}"
  let some version := version?
    | throw s!"{regulaPinFile}: missing VERSION"
  let some commit := commit?
    | throw s!"{regulaPinFile}: missing COMMIT"
  return { version, commit }

structure BaseRef where
  value : String
  nonEmpty : value ≠ ""
  notFlag : !value.startsWith "-" = true

def BaseRef.parse (raw : String) : Except String BaseRef :=
  if h1 : raw = "" then
    .error s!"invalid --base-ref value: {raw.quote}"
  else if h2 : raw.startsWith "-" then
    .error s!"invalid --base-ref value: {raw.quote}"
  else
    .ok ⟨raw, h1, by simp [h2]⟩

structure CheckOpts where
  baseRef? : Option BaseRef := none

def isRegularGitMode (mode : String) : Bool :=
  mode == "100644" || mode == "100755"

inductive GitIndexEntry where
  | absent
  | regular (oid : String)
  | invalid (detail : String)

def parseGitIndexHeader (expectedPath path : String) (fields : List String) : Option String :=
  match fields with
  | [mode, oid, "0"] =>
    if path == expectedPath && isRegularGitMode mode && oid != "" then some oid else none
  | _ => none

def parseGitIndexEntry (expectedPath raw : String) : GitIndexEntry :=
  match raw.splitOn "\x00" with
  | [""] => .absent
  | [entry, ""] =>
    match entry.splitOn "\t" with
    | [header, path] =>
      match parseGitIndexHeader expectedPath path (header.splitOn " ") with
      | some oid => .regular oid
      | none => .invalid entry
    | _ => .invalid entry
  | _ => .invalid (raw.replace "\x00" "; ")

theorem parseGitIndexHeader_eq_some_iff (expectedPath path oid : String) (fields : List String) :
    parseGitIndexHeader expectedPath path fields = some oid ↔
      path = expectedPath ∧
      oid ≠ "" ∧
      ∃ mode, (mode = "100644" ∨ mode = "100755") ∧ fields = [mode, oid, "0"] := by
  unfold parseGitIndexHeader isRegularGitMode
  constructor
  · intro h
    split at h
    · split at h
      · rename_i mode _ hc
        simp only [Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
        exact ⟨hc.1.1, hc.2, mode, hc.1.2, rfl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, hoid, mode, hmode, rfl⟩
    rcases hmode with rfl | rfl <;> simp [hoid]

theorem parseGitIndexEntry_regular_iff (expectedPath raw oid : String) :
    parseGitIndexEntry expectedPath raw = .regular oid ↔
      ∃ entry header mode,
        raw.splitOn "\x00" = [entry, ""] ∧
        entry.splitOn "\t" = [header, expectedPath] ∧
        (mode = "100644" ∨ mode = "100755") ∧
        oid ≠ "" ∧
        header.splitOn " " = [mode, oid, "0"] := by
  unfold parseGitIndexEntry
  constructor
  · intro h
    split at h
    · cases h
    · rename_i entry hr
      split at h
      · rename_i header path ht
        split at h
        · rename_i oid' hh
          cases h
          have ⟨hp, hoid, mode, hmode, hf⟩ :=
            (parseGitIndexHeader_eq_some_iff expectedPath path oid (header.splitOn " ")).mp hh
          subst hp
          exact ⟨entry, header, mode, hr, ht, hmode, hoid, hf⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨entry, header, mode, hr, ht, hmode, hoid, hf⟩
    have hh :=
      (parseGitIndexHeader_eq_some_iff expectedPath expectedPath oid (header.splitOn " ")).mpr
        ⟨rfl, hoid, mode, hmode, hf⟩
    simp [hr, ht, hh]

def checkWorkingTreeRegularFile (path : String) : IO (Option String) := do
  let comps := path.splitOn "/"
  if comps.any (fun c => c.isEmpty || c == "." || c == "..") then
    return some s!"{path} is not a normalized relative path"
  match comps with
  | [] => return some s!"{path} is not a normalized relative path"
  | first :: rest => walk first rest ""
where
  walk (seg : String) (rest : List String) (cur : String) : IO (Option String) := do
    let dir : System.FilePath := if cur.isEmpty then "." else cur
    let entries ← try dir.readDir catch _ => return some s!"cannot list directory {dir} for {path}"
    unless entries.any (·.fileName == seg) do
      return some s!"{path} does not exist in the working tree with that exact spelling"
    let next := if cur.isEmpty then seg else s!"{cur}/{seg}"
    let info ← try System.FilePath.symlinkMetadata next catch _ =>
      return some s!"cannot inspect {next} in the working tree"
    match rest with
    | [] =>
      unless info.type == .file do
        return some s!"{path} is not a regular file in the working tree"
      return none
    | nextSeg :: tl =>
      unless info.type == .dir do
        return some s!"{next} is not a directory in the working tree"
      walk nextSeg tl next

def checkCommittedRegularFile (path : String) : IO (Option String) := do
  let staged ← git #["ls-files", "--stage", "-z", "--full-name", "--", path]
  match parseGitIndexEntry path staged with
  | .absent =>
    return some s!"{path} is not tracked at that exact path in Git's index"
  | .invalid detail =>
    return some s!"{path} is not a regular staged file at that exact path in Git's index ({detail})"
  | .regular _ =>
    checkWorkingTreeRegularFile path

def defaultBaseRefs : List String :=
  ["refs/remotes/origin/main", "refs/heads/main"]

def resolveCommit (ref : String) : IO (Option String) := do
  let known ← IO.Process.output
    { cmd := "git", args := #["rev-parse", "--verify", "--quiet", "--end-of-options", ref ++ "^{commit}"] }
  if known.exitCode == 0 then
    return some known.stdout.trimAscii.toString
  else if known.exitCode == 1 then
    return none
  else
    throw <| IO.userError s!"NO-COMMENTS: git rev-parse for {ref} failed:\n{known.stderr}"

def exactRefExists (fullRef : String) : IO Bool := do
  let res ← IO.Process.output
    { cmd := "git", args := #["show-ref", "--verify", "--quiet", "--", fullRef] }
  if res.exitCode == 0 then
    return true
  else if res.exitCode == 1 then
    return false
  else
    throw <| IO.userError s!"NO-COMMENTS: git show-ref for {fullRef} failed:\n{res.stderr}"

def resolveDefaultBaseCommit : IO String := do
  for ref in defaultBaseRefs do
    if ← exactRefExists ref then
      let some sha ← resolveCommit ref
        | throw <| IO.userError s!"NO-COMMENTS: default base ref {ref} does not name a commit"
      match BaseRef.parse sha with
      | .ok base => return base.value
      | .error e =>
        throw <| IO.userError s!"NO-COMMENTS: default base ref {ref} resolved to invalid commit ({e})"
  throw <| IO.userError "NO-COMMENTS: neither refs/remotes/origin/main nor refs/heads/main names a commit; fetch the base branch or pass --base-ref <ref>"

def readNoCommentsPin : IO NoCommentsPin := do
  let raw ← IO.FS.readFile noCommentsPinFile
  match parseNoCommentsPin raw with
  | .ok pin => return pin
  | .error e => throw <| IO.userError s!"NO-COMMENTS: {e}"

def platformAsset (pin : NoCommentsPin) : IO (String × String) := do
  let target := System.Platform.target
  let arch ←
    if target.isEmpty then
      let o ← IO.Process.output { cmd := "uname", args := #["-m"] }
      if o.exitCode == 0 then pure o.stdout.trimAscii.toString else pure ""
    else pure ""
  if System.Platform.isOSX then
    if target.startsWith "arm64-" || target.startsWith "aarch64-" ||
        (target.isEmpty && (arch == "arm64" || arch == "aarch64")) then
      return ("no-comments-darwin-arm64", pin.darwinArm64Sha256)
    throw <| IO.userError s!"NO-COMMENTS: unsupported macOS target {target.quote} (pinned release supports darwin-arm64 and linux-x86_64)"
  if System.Platform.isLinux then
    if target.startsWith "x86_64-" || (target.isEmpty && arch == "x86_64") then
      return ("no-comments-linux-x86_64", pin.linuxX86_64Sha256)
    throw <| IO.userError s!"NO-COMMENTS: unsupported Linux target {target.quote} (pinned release supports darwin-arm64 and linux-x86_64)"
  throw <| IO.userError s!"NO-COMMENTS: unsupported platform target {target.quote} (pinned release supports darwin-arm64 and linux-x86_64)"

def parseSha256Output (tool raw : String) : IO String := do
  let firstLine := (raw.splitOn "\n").headD ""
  let tokens := ((firstLine.replace "\t" " ").splitOn " ").filter (· ≠ "")
  match tokens with
  | digest :: _ =>
    if isSha256 digest then
      return digest
    throw <| IO.userError s!"NO-COMMENTS: {tool} produced invalid SHA-256 digest {digest.quote}"
  | [] =>
    throw <| IO.userError s!"NO-COMMENTS: {tool} produced empty output"

def sha256Cmd (rule : String) : IO (String × Array String) := do
  if System.Platform.isOSX then
    return ("shasum", #["-a", "256"])
  else if System.Platform.isLinux then
    return ("sha256sum", #[])
  else
    throw <| IO.userError s!"{rule}: unsupported platform target {System.Platform.target.quote} for SHA-256 verification"

def sha256File (path : System.FilePath) : IO String := do
  let (cmd, baseArgs) ← sha256Cmd "NO-COMMENTS"
  let o ← IO.Process.output { cmd, args := baseArgs ++ #["--", path.toString] }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"NO-COMMENTS: {cmd} failed on {path}:\n{o.stderr}"
  parseSha256Output cmd o.stdout

def sha256Batch (rule : String) (paths : Array String) : IO (Array String) := do
  if paths.isEmpty then
    return #[]
  let (cmd, baseArgs) ← sha256Cmd rule
  let o ← IO.Process.output { cmd, args := baseArgs ++ #["--"] ++ paths }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"{rule}: {cmd} failed:\n{o.stderr}"
  unless o.stdout.endsWith "\n" do
    throw <| IO.userError s!"{rule}: {cmd} output did not end with newline"
  let lines := (o.stdout.splitOn "\n").dropLast.toArray
  unless lines.size == paths.size do
    throw <| IO.userError s!"{rule}: {cmd} returned {lines.size} lines for {paths.size} paths"
  let mut digests : Array String := #[]
  for (arg, line) in paths.zip lines do
    let some digestSlice := line.dropSuffix? ("  " ++ arg)
      | throw <| IO.userError s!"{rule}: {cmd} returned unexpected output line for {arg.quote}: {line.quote}"
    let digest := digestSlice.toString
    unless isSha256 digest do
      throw <| IO.userError s!"{rule}: {cmd} produced invalid SHA-256 digest {digest.quote}"
    digests := digests.push digest
  return digests

def buildPathPrefixes (isAbs : Bool) : List String → Option (List String × String)
  | [] => none
  | first :: rest =>
    let p0 := if isAbs then "/" ++ first else first
    some (go [] p0 rest)
where
  go (acc : List String) (cur : String) : List String → List String × String
    | [] => (acc.reverse, cur)
    | seg :: tl => go (cur :: acc) (cur ++ "/" ++ seg) tl

def splitRegularPath (raw : String) : Except String (List String × String) :=
  if raw.isEmpty then
    .error "path is empty"
  else if raw.contains '\x00' then
    .error "path contains NUL byte"
  else if raw.startsWith "//" then
    .error "path starts with '//'"
  else if raw.endsWith "/" then
    .error "path ends with '/'"
  else
    let isAbs := raw.startsWith "/"
    let segs := (raw.splitOn "/").filter (· ≠ "")
    match buildPathPrefixes isAbs segs with
    | some res => .ok res
    | none => .error "path has no components"

def checkNoSymlinkPath (rule label raw : String) (expected : IO.FS.FileType) (what : String) :
    IO System.FilePath := do
  let (dirPrefixes, finalPath) ← match splitRegularPath raw with
    | .ok res => pure res
    | .error e => throw <| IO.userError s!"{rule}: {label} ({raw.quote}) is invalid: {e}"
  for p in dirPrefixes do
    let info ← try System.FilePath.symlinkMetadata p catch _ =>
      throw <| IO.userError s!"{rule}: {label} ({raw.quote}) cannot inspect path component {p.quote}"
    unless info.type == .dir do
      throw <| IO.userError s!"{rule}: {label} ({raw.quote}) traverses non-directory or symlink component {p.quote}"
  let info ← try System.FilePath.symlinkMetadata finalPath catch _ =>
    throw <| IO.userError s!"{rule}: {label} ({raw.quote}) does not exist or cannot be inspected"
  unless info.type == expected do
    throw <| IO.userError s!"{rule}: {label} ({raw.quote}) is not {what} (symlinks are rejected)"
  return System.FilePath.mk finalPath

def checkNoSymlinkRegularFile (label raw : String) : IO System.FilePath :=
  checkNoSymlinkPath "NO-COMMENTS" label raw .file "a regular file"

def checkNoSymlinkDir (rule label raw : String) : IO System.FilePath :=
  checkNoSymlinkPath rule label raw .dir "a directory"

def copyFileBytes (src dst : System.FilePath) : IO Unit := do
  let hIn ← IO.FS.Handle.mk src .read
  let hOut ← IO.FS.Handle.mk dst .write
  repeat
    let chunk ← hIn.read 262144
    if chunk.isEmpty then
      break
    hOut.write chunk
  hOut.flush

def noCommentsCacheDirPrefixes (expectedSha : String) : List String :=
  [".lake", ".lake/cache", ".lake/cache/no-comments", s!".lake/cache/no-comments/{expectedSha}"]

def noCommentsCacheBinPath (expectedSha : String) : System.FilePath :=
  System.FilePath.mk s!".lake/cache/no-comments/{expectedSha}/no-comments"

def checkDirChain (rule : String) (prefixes : List String) : IO Unit := do
  for p in prefixes do
    let info ← try System.FilePath.symlinkMetadata p catch _ =>
      throw <| IO.userError s!"{rule}: cache directory {p} does not exist or cannot be inspected"
    unless info.type == .dir do
      throw <| IO.userError s!"{rule}: cache path {p} is not a real directory (symlinks are rejected)"

def ensureDirChain (rule : String) (prefixes : List String) : IO Unit := do
  for p in prefixes do
    let existing? ← try
      some <$> System.FilePath.symlinkMetadata p
    catch
      | .noFileOrDirectory .. => pure none
      | e => throw e
    match existing? with
    | some info =>
      unless info.type == .dir do
        throw <| IO.userError s!"{rule}: cache path {p} is not a real directory (symlinks are rejected)"
    | none =>
      try
        IO.FS.createDir p
      catch
        | .alreadyExists .. =>
          let raced ← try System.FilePath.symlinkMetadata p catch _ =>
            throw <| IO.userError s!"{rule}: cannot inspect cache directory {p} after concurrent creation"
          unless raced.type == .dir do
            throw <| IO.userError s!"{rule}: cache path {p} is not a real directory (symlinks are rejected)"
        | e =>
          throw <| IO.userError s!"{rule}: failed to create cache directory {p}: {e}"
      let created ← try System.FilePath.symlinkMetadata p catch _ =>
        throw <| IO.userError s!"{rule}: cannot inspect cache directory {p} after creation"
      unless created.type == .dir do
        throw <| IO.userError s!"{rule}: cache path {p} is not a real directory (symlinks are rejected)"

def verifyExistingDirChain (rule : String) (prefixes : List String) : IO Bool := do
  for p in prefixes do
    let existing? ← try
      some <$> System.FilePath.symlinkMetadata p
    catch
      | .noFileOrDirectory .. => pure none
      | e => throw e
    match existing? with
    | none => return false
    | some info =>
      unless info.type == .dir do
        throw <| IO.userError s!"{rule}: cache path {p} is not a real directory (symlinks are rejected)"
  return true

def checkCacheDirChain (expectedSha : String) : IO Unit :=
  checkDirChain "NO-COMMENTS" (noCommentsCacheDirPrefixes expectedSha)

def ensureNoCommentsCacheDir (expectedSha : String) : IO System.FilePath := do
  ensureDirChain "NO-COMMENTS" (noCommentsCacheDirPrefixes expectedSha)
  return System.FilePath.mk s!".lake/cache/no-comments/{expectedSha}"

def verifyNoCommentsCachePath (expectedSha : String) : IO (Option System.FilePath) := do
  unless ← verifyExistingDirChain "NO-COMMENTS" (noCommentsCacheDirPrefixes expectedSha) do
    return none
  let cacheBin := noCommentsCacheBinPath expectedSha
  let binInfo? ← try
    some <$> cacheBin.symlinkMetadata
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  let some info := binInfo? | return none
  unless info.type == .file do
    throw <| IO.userError s!"NO-COMMENTS: cached binary path {cacheBin} is not a regular file (symlinks are rejected)"
  let actual ← sha256File cacheBin
  unless actual == expectedSha do
    throw <| IO.userError s!"NO-COMMENTS: cached binary {cacheBin} SHA-256 mismatch: expected {expectedSha}, got {actual}"
  return some cacheBin

def stageNoCommentsBin (expectedSha sourceLabel : String) (populate : System.FilePath → IO Unit) :
    IO System.FilePath := do
  let cacheDir ← ensureNoCommentsCacheDir expectedSha
  let cacheBin := noCommentsCacheBinPath expectedSha
  let preBin? ← try
    some <$> cacheBin.symlinkMetadata
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  if let some info := preBin? then
    unless info.type == .file do
      throw <| IO.userError s!"NO-COMMENTS: cached binary path {cacheBin} is not a regular file (symlinks are rejected)"
  let mk ← IO.Process.output { cmd := "mktemp", args := #[(cacheDir / "no-comments.tmp.XXXXXX").toString] }
  unless mk.exitCode == 0 do
    throw <| IO.userError s!"NO-COMMENTS: mktemp failed in {cacheDir}:\n{mk.stderr}"
  let tmpRaw := mk.stdout.trimAscii.toString
  let expectedPrefix := cacheDir.toString ++ "/no-comments.tmp."
  unless tmpRaw.startsWith expectedPrefix && (tmpRaw.splitOn "/").length == 5 do
    throw <| IO.userError s!"NO-COMMENTS: mktemp returned unexpected staging path {tmpRaw.quote}"
  let tmpPath := System.FilePath.mk tmpRaw
  try
    let tmpPre ← try tmpPath.symlinkMetadata catch _ =>
      throw <| IO.userError s!"NO-COMMENTS: staging file {tmpPath} cannot be inspected"
    unless tmpPre.type == .file do
      throw <| IO.userError s!"NO-COMMENTS: staging path {tmpPath} is not a regular file"
    populate tmpPath
    let tmpPost ← try tmpPath.symlinkMetadata catch _ =>
      throw <| IO.userError s!"NO-COMMENTS: staging file {tmpPath} cannot be inspected after staging"
    unless tmpPost.type == .file do
      throw <| IO.userError s!"NO-COMMENTS: staging path {tmpPath} is not a regular file after staging"
    let actual ← sha256File tmpPath
    unless actual == expectedSha do
      throw <| IO.userError s!"NO-COMMENTS: {sourceLabel} SHA-256 mismatch: expected {expectedSha}, got {actual}"
    IO.setAccessRights tmpPath {
      user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }
      other := { read := true, execution := true }
    }
    checkCacheDirChain expectedSha
    let preRenameBin? ← try
      some <$> cacheBin.symlinkMetadata
    catch
      | .noFileOrDirectory .. => pure none
      | e => throw e
    if let some info := preRenameBin? then
      unless info.type == .file do
        throw <| IO.userError s!"NO-COMMENTS: cached binary path {cacheBin} is not a regular file (symlinks are rejected)"
    IO.FS.rename tmpPath cacheBin
    let some verified ← verifyNoCommentsCachePath expectedSha
      | throw <| IO.userError s!"NO-COMMENTS: cached binary {cacheBin} missing after staging"
    return verified
  finally
    try
      IO.FS.removeFile tmpPath
    catch _ => pure ()

def ensureNoCommentsBin (pin : NoCommentsPin) : IO System.FilePath := do
  let (assetName, expectedSha) ← platformAsset pin
  match ← IO.getEnv "NO_COMMENTS_BIN" with
  | some raw =>
    let verifiedSrc ← checkNoSymlinkRegularFile "NO_COMMENTS_BIN" raw
    stageNoCommentsBin expectedSha s!"NO_COMMENTS_BIN ({raw.quote})" fun tmpPath =>
      copyFileBytes verifiedSrc tmpPath
  | none =>
    if let some cacheBin ← verifyNoCommentsCachePath expectedSha then
      return cacheBin
    let url := s!"https://github.com/rbeauchamp/lean-no-comments/releases/download/{pin.version}/{assetName}"
    stageNoCommentsBin expectedSha s!"downloaded {assetName} ({pin.version})" fun tmpPath => do
      let dl ← IO.Process.output {
        cmd := "curl"
        args := #[
          "-sSfL", "--proto", "=https", "--tlsv1.2",
          "--connect-timeout", "15", "--retry", "2", "--retry-delay", "2",
          "--speed-time", "30", "--speed-limit", "1024",
          "-o", tmpPath.toString, "--", url
        ]
      }
      unless dl.exitCode == 0 do
        throw <| IO.userError s!"NO-COMMENTS: failed to download {url}:\n{dl.stderr}"

def checkComments (opts : CheckOpts) : IO (Array Rejection) := do
  let mut admissionErrs : Array Rejection := #[]
  for path in [noCommentsPinFile, noCommentsConfigFile, noCommentsRatchetFile] do
    if let some err ← checkCommittedRegularFile path then
      admissionErrs := admissionErrs.push { rule := "NO-COMMENTS", message := err }
  unless admissionErrs.isEmpty do
    return admissionErrs
  let pin ← readNoCommentsPin
  let bin ← ensureNoCommentsBin pin
  let baseRefArg ← match opts.baseRef? with
    | some ref => pure ref.value
    | none => resolveDefaultBaseCommit
  let args := #["check", "--base-ref", baseRefArg]
  let out ← IO.Process.output { cmd := bin.toString, args }
  if out.exitCode == 0 then
    return #[]
  let raw := (out.stderr ++ "\n" ++ out.stdout).trimAscii.toString
  let lines := (((raw.splitOn "\n").map (·.trimAscii.toString)).filter (· ≠ "")).toArray
  if lines.isEmpty then
    return #[{ rule := "NO-COMMENTS", message := s!"{bin} check exited with status {out.exitCode}" }]
  return lines.map fun l => { rule := "NO-COMMENTS", message := l }

def listComments (target? : Option String) : IO Unit := do
  let configErrs ← checkConfig
  unless configErrs.isEmpty do
    let details := "\n".intercalate (configErrs.toList.map fun e => s!"[{e.rule}] {e.message}")
    throw <| IO.userError details
  for path in [noCommentsPinFile, noCommentsConfigFile] do
    if let some err ← checkCommittedRegularFile path then
      throw <| IO.userError s!"NO-COMMENTS: {err}"
  let pin ← readNoCommentsPin
  let bin ← ensureNoCommentsBin pin
  let args := match target? with
    | none => #["inventory"]
    | some file => #["inventory", "--file", file]
  let out ← IO.Process.output { cmd := bin.toString, args }
  unless out.stdout.isEmpty do
    IO.print out.stdout
  unless out.exitCode == 0 do
    let detail := out.stderr.trimAscii.toString
    throw <| IO.userError (if detail.isEmpty then s!"{bin} inventory exited with status {out.exitCode}" else detail)

def readRegulaPin : IO RegulaPin := do
  let raw ← IO.FS.readFile regulaPinFile
  match parseRegulaPin raw with
  | .ok pin => return pin
  | .error e => throw <| IO.userError s!"REGULA: {e}"

def regulaBasePrefixes : List String :=
  [".lake", ".lake/cache", ".lake/cache/regula"]

def regulaCacheDirPath (commit : String) : System.FilePath :=
  System.FilePath.mk s!".lake/cache/regula/{commit}"

def regulaCachePrefixes (commit : String) : List String :=
  regulaBasePrefixes ++ [s!".lake/cache/regula/{commit}"]

def gitIn (dir : System.FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output { cmd := "git", args := #["-C", dir.toString, "-c", "core.fsmonitor=false"] ++ args }

def checkRegularChildFile (rule : String) (dir : System.FilePath) (rel : String) : IO Unit := do
  let path := dir / rel
  let info ← try path.symlinkMetadata catch _ =>
    throw <| IO.userError s!"{rule}: {path} does not exist or cannot be inspected"
  unless info.type == .file do
    throw <| IO.userError s!"{rule}: {path} is not a regular file (symlinks are rejected)"

def checkAbsentPath (rule : String) (dir : System.FilePath) (rel : String) : IO Unit := do
  let path := dir / rel
  let info? ← try
    some <$> path.symlinkMetadata
  catch
    | .noFileOrDirectory .. => pure none
    | e => throw e
  if info?.isSome then
    throw <| IO.userError s!"{rule}: {path} must not exist in checkout"

def verifyRegulaCheckout (pin : RegulaPin) (dir : System.FilePath) (checkTag checkIgnored : Bool) : IO Unit := do
  checkRegularChildFile "REGULA" dir "lakefile.toml"
  checkRegularChildFile "REGULA" dir "lean-toolchain"
  checkAbsentPath "REGULA" dir "lakefile.lean"
  let gitMeta ← try (dir / ".git").symlinkMetadata catch _ =>
    throw <| IO.userError s!"REGULA: {dir / ".git"} does not exist or cannot be inspected"
  unless gitMeta.type == .dir do
    throw <| IO.userError s!"REGULA: {dir / ".git"} must be a real directory (symlinks and gitfiles are rejected)"
  let headOut ← gitIn dir #["rev-parse", "--verify", "--quiet", "--end-of-options", "HEAD^{commit}"]
  unless headOut.exitCode == 0 do
    throw <| IO.userError s!"REGULA: git rev-parse HEAD failed in {dir}:\n{headOut.stderr}"
  let actualHead := headOut.stdout.trimAscii.toString
  unless actualHead == pin.commit do
    throw <| IO.userError s!"REGULA: checkout {dir} HEAD {actualHead.quote} does not match pinned commit {pin.commit.quote}"
  if checkTag then
    let tagRef := s!"refs/tags/{pin.version}" ++ "^{commit}"
    let tagOut ← gitIn dir #["rev-parse", "--verify", "--quiet", "--end-of-options", tagRef]
    unless tagOut.exitCode == 0 do
      throw <| IO.userError s!"REGULA: git rev-parse {pin.version} failed in {dir}:\n{tagOut.stderr}"
    let actualTag := tagOut.stdout.trimAscii.toString
    unless actualTag == pin.commit do
      throw <| IO.userError s!"REGULA: tag {pin.version} in {dir} resolves to {actualTag.quote}, expected {pin.commit.quote}"
  let statusArgs := if checkIgnored then
    #["status", "--porcelain=v1", "-z", "--untracked-files=all", "--ignored"]
  else
    #["status", "--porcelain=v1", "-z", "--untracked-files=all"]
  let statusOut ← gitIn dir statusArgs
  unless statusOut.exitCode == 0 do
    throw <| IO.userError s!"REGULA: git status failed in {dir}:\n{statusOut.stderr}"
  unless statusOut.stdout.isEmpty do
    throw <| IO.userError s!"REGULA: checkout {dir} has uncommitted, untracked, or ignored files"

def stageRegulaCheckout (pin : RegulaPin) : IO System.FilePath := do
  ensureDirChain "REGULA" regulaBasePrefixes
  let cacheDir := regulaCacheDirPath pin.commit
  let mk ← IO.Process.output { cmd := "mktemp", args := #["-d", ".lake/cache/regula/regula.tmp.XXXXXX"] }
  unless mk.exitCode == 0 do
    throw <| IO.userError s!"REGULA: mktemp -d failed in .lake/cache/regula:\n{mk.stderr}"
  let tmpRaw := mk.stdout.trimAscii.toString
  let expectedPrefix := ".lake/cache/regula/regula.tmp."
  unless tmpRaw.startsWith expectedPrefix && (tmpRaw.splitOn "/").length == 4 do
    throw <| IO.userError s!"REGULA: mktemp -d returned unexpected staging path {tmpRaw.quote}"
  let tmpPath := System.FilePath.mk tmpRaw
  try
    let tmpInfo ← try tmpPath.symlinkMetadata catch _ =>
      throw <| IO.userError s!"REGULA: staging directory {tmpPath} cannot be inspected"
    unless tmpInfo.type == .dir do
      throw <| IO.userError s!"REGULA: staging path {tmpPath} is not a real directory"
    let initOut ← gitIn tmpPath #["init", "--quiet"]
    unless initOut.exitCode == 0 do
      throw <| IO.userError s!"REGULA: git init failed in {tmpPath}:\n{initOut.stderr}"
    let refspec := s!"refs/tags/{pin.version}:refs/tags/{pin.version}"
    let fetchOut ← gitIn tmpPath #["fetch", "--quiet", "--depth", "1", "--no-tags", "--", regulaRepoUrl, refspec]
    unless fetchOut.exitCode == 0 do
      throw <| IO.userError s!"REGULA: failed to fetch {pin.version} from {regulaRepoUrl} (set REGULA_DIR for offline reuse):\n{fetchOut.stderr}"
    let tagRef := s!"refs/tags/{pin.version}" ++ "^{commit}"
    let tagOut ← gitIn tmpPath #["rev-parse", "--verify", "--quiet", "--end-of-options", tagRef]
    unless tagOut.exitCode == 0 && tagOut.stdout.trimAscii.toString == pin.commit do
      throw <| IO.userError s!"REGULA: fetched tag {pin.version} does not match pinned commit {pin.commit}"
    let coOut ← gitIn tmpPath #["checkout", "--quiet", "--detach", pin.commit]
    unless coOut.exitCode == 0 do
      throw <| IO.userError s!"REGULA: git checkout {pin.commit} failed in {tmpPath}:\n{coOut.stderr}"
    verifyRegulaCheckout pin tmpPath true true
    checkDirChain "REGULA" regulaBasePrefixes
    let preRename? ← try
      some <$> cacheDir.symlinkMetadata
    catch
      | .noFileOrDirectory .. => pure none
      | e => throw e
    match preRename? with
    | some info =>
      unless info.type == .dir do
        throw <| IO.userError s!"REGULA: cache path {cacheDir} is not a real directory (symlinks are rejected)"
      verifyRegulaCheckout pin cacheDir true true
      return cacheDir
    | none =>
      try
        IO.FS.rename tmpPath cacheDir
      catch e =>
        let raced? ← try
          some <$> cacheDir.symlinkMetadata
        catch
          | .noFileOrDirectory .. => pure none
          | _ => pure none
        match raced? with
        | some info =>
          unless info.type == .dir do
            throw <| IO.userError s!"REGULA: cache path {cacheDir} is not a real directory (symlinks are rejected)"
          verifyRegulaCheckout pin cacheDir true true
          return cacheDir
        | none =>
          throw <| IO.userError s!"REGULA: failed to stage {cacheDir}: {e}"
      checkDirChain "REGULA" (regulaCachePrefixes pin.commit)
      verifyRegulaCheckout pin cacheDir true true
      return cacheDir
  finally
    try
      IO.FS.removeDirAll tmpPath
    catch _ => pure ()

def ensureRegulaDir (pin : RegulaPin) : IO System.FilePath := do
  match ← IO.getEnv "REGULA_DIR" with
  | some raw =>
    let dir ← checkNoSymlinkDir "REGULA" "REGULA_DIR" raw
    verifyRegulaCheckout pin dir false false
    return dir
  | none =>
    if ← verifyExistingDirChain "REGULA" (regulaCachePrefixes pin.commit) then
      let cacheDir := regulaCacheDirPath pin.commit
      verifyRegulaCheckout pin cacheDir true true
      return cacheDir
    stageRegulaCheckout pin

def regulaEnv (proofDir : String) : Array (String × Option String) :=
  #[("REGULA_PROOF", some proofDir), ("REGULA_FULL", none),
    ("REGULA_SHARD", none), ("REGULA_RECEIPT_OUT", none),
    ("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LEAN_GITHASH", none),
    ("LAKE_CACHE_DIR", some ""), ("LAKE_NO_CACHE", some "true"),
    ("LAKE_ARTIFACT_CACHE", some "false"), ("LAKE_RESTORE_ARTIFACTS", some "false"),
    ("LAKE_CONFIG", some ""), ("LAKE_CACHE_KEY", none),
    ("LAKE_CACHE_ARTIFACT_ENDPOINT", none), ("LAKE_CACHE_REVISION_ENDPOINT", none),
    ("LAKE_CACHE_SERVICE", none), ("LAKE_PKG_URL_MAP", none)]

def splitNonEmptyLines (raw : String) : Array String :=
  (((raw.splitOn "\n").map (·.trimAscii.toString)).filter (· ≠ "")).toArray

inductive WalkItemKind where
  | dir
  | file (size : UInt64)
  | symlink
  | other
  deriving BEq

structure WalkItem where
  relPath : String
  kind : WalkItemKind

partial def walkDirEntries (root : System.FilePath) (skipTopGit : Bool) : IO (Array WalkItem) := do
  let rec go (curRel : String) (acc : Array WalkItem) : IO (Array WalkItem) := do
    let dirPath := if curRel.isEmpty then root else root / curRel
    let rawEntries ← dirPath.readDir
    let entries := rawEntries.qsort (fun a b => a.fileName < b.fileName)
    let mut out := acc
    for ent in entries do
      let name := ent.fileName
      if skipTopGit && curRel.isEmpty && name == ".git" then
        continue
      let rel := if curRel.isEmpty then name else s!"{curRel}/{name}"
      let finfo ← (root / rel).symlinkMetadata
      match finfo.type with
      | .dir =>
        out := out.push { relPath := rel, kind := .dir }
        out ← go rel out
      | .file =>
        out := out.push { relPath := rel, kind := .file finfo.byteSize }
      | .symlink =>
        out := out.push { relPath := rel, kind := .symlink }
      | .other =>
        out := out.push { relPath := rel, kind := .other }
    return out
  go "" #[]

def checkExtractedRegulaTree (dir : System.FilePath) : IO Unit := do
  checkRegularChildFile "REGULA" dir "lakefile.toml"
  checkRegularChildFile "REGULA" dir "lean-toolchain"
  checkAbsentPath "REGULA" dir "lakefile.lean"
  for item in ← walkDirEntries dir false do
    unless item.kind matches .dir | .file _ do
      throw <| IO.userError s!"REGULA: extracted checkout entry {dir / item.relPath} is not a regular file or directory"

inductive SnapshotEntry where
  | dir (relPath : String)
  | fileDigest (relPath : String) (size : UInt64) (sha256 : String)
  | fileBytes (relPath : String) (bytes : ByteArray)
  | symlink (relPath : String) (target : String)
  | other (relPath : String)
  deriving BEq

structure WorkspaceSnapshot where
  status : String
  stage : String
  workDiff : String
  indexDiff : String
  refs : String
  headCode : UInt32
  headOut : String
  entries : Array SnapshotEntry
  deriving BEq

def isBatchHashablePath (relPath : String) : Bool :=
  !relPath.contains '\n' && !relPath.contains '\r' && !relPath.contains '\\'

def snapshotWorkspace : IO WorkspaceSnapshot := do
  let status ← git #["status", "--porcelain=v1", "-z", "--untracked-files=all", "--ignored"]
  let stage ← git #["ls-files", "--stage", "-z"]
  let workDiff ← git #["diff", "--no-color", "--binary"]
  let indexDiff ← git #["diff", "--cached", "--no-color", "--binary"]
  let refs ← git #["for-each-ref", "--format=%(refname) %(objectname)"]
  let headRes ← IO.Process.output { cmd := "git", args := #["rev-parse", "--verify", "--quiet", "HEAD"] }
  let items ← walkDirEntries "." true
  let mut batchIndices : Array Nat := #[]
  let mut batchPaths : Array String := #[]
  for h : idx in [:items.size] do
    let item := items[idx]
    if let .file _ := item.kind then
      if isBatchHashablePath item.relPath then
        batchIndices := batchIndices.push idx
        batchPaths := batchPaths.push ("./" ++ item.relPath)
  let mut digests : Std.HashMap Nat String := {}
  let mut pos := 0
  while pos < batchPaths.size do
    let stop := min (pos + 200) batchPaths.size
    let chunkPaths := batchPaths.extract pos stop
    let chunkDigests ← sha256Batch "REGULA" chunkPaths
    for j in [:chunkPaths.size] do
      digests := digests.insert batchIndices[pos + j]! chunkDigests[j]!
    pos := stop
  let mut entries : Array SnapshotEntry := #[]
  for h : idx in [:items.size] do
    let item := items[idx]
    match item.kind with
    | .dir => entries := entries.push (.dir item.relPath)
    | .other => entries := entries.push (.other item.relPath)
    | .symlink =>
      let rl ← IO.Process.output { cmd := "readlink", args := #["--", "./" ++ item.relPath] }
      unless rl.exitCode == 0 do
        throw <| IO.userError s!"REGULA: readlink failed on {item.relPath}:\n{rl.stderr}"
      entries := entries.push (.symlink item.relPath rl.stdout)
    | .file size =>
      match digests.get? idx with
      | some digest => entries := entries.push (.fileDigest item.relPath size digest)
      | none => entries := entries.push (.fileBytes item.relPath (← IO.FS.readBinFile item.relPath))
  return { status, stage, workDiff, indexDiff, refs, headCode := headRes.exitCode, headOut := headRes.stdout, entries }

def parseStrictNat (s : String) : Option Nat :=
  if !s.isEmpty && s.all (fun c => '0' ≤ c && c ≤ '9') then s.toNat? else none

def parseRegulaCoverageLine (line : String) : Option (Nat × Nat) := do
  let body ← (line.dropPrefix? "  regula: read ").map (·.toString)
  let rest ← (body.dropSuffix? " of their constants").map (·.toString)
  match rest.splitOn " claimed modules and " with
  | [modsStr, declsStr] =>
    let nMods ← parseStrictNat modsStr
    let nDecls ← parseStrictNat declsStr
    return (nMods, nDecls)
  | _ => none

structure CanonicalPosixPath where
  path : System.FilePath
  abs : path.toString.startsWith "/" = true

def pathSegments (p : System.FilePath) : List String :=
  (p.toString.splitOn "/").filter (· ≠ "")

def isSameOrSubpath (root target : CanonicalPosixPath) : Bool :=
  (pathSegments root.path).isPrefixOf (pathSegments target.path)

theorem isSameOrSubpath_eq_true_iff (root target : CanonicalPosixPath) :
    isSameOrSubpath root target = true ↔
      ∃ rest, pathSegments target.path = pathSegments root.path ++ rest := by
  unfold isSameOrSubpath
  exact List.isPrefixOf_iff_prefix.trans
    ⟨fun ⟨rest, h⟩ => ⟨rest, h.symm⟩, fun ⟨rest, h⟩ => ⟨rest, h.symm⟩⟩

def CanonicalPosixPath.ofRealPath (rule label : String) (raw : System.FilePath) (checkSymlinks : Bool) :
    IO CanonicalPosixPath := do
  let real ← IO.FS.realPath raw
  let s := real.toString
  if s.contains '\n' || s.contains '\r' || s.contains '\x00' then
    throw <| IO.userError s!"{rule}: resolved {label} {s.quote} contains control characters"
  if (pathSegments real).any (fun seg => seg == "." || seg == "..") then
    throw <| IO.userError s!"{rule}: resolved {label} {s.quote} contains relative segments"
  if checkSymlinks then
    discard <| checkNoSymlinkDir rule label s
  if h : s.startsWith "/" then
    return ⟨real, h⟩
  else
    throw <| IO.userError s!"{rule}: resolved {label} {s.quote} is not an absolute POSIX path"

def resolveScratchParent : IO System.FilePath := do
  for var in ["TMPDIR", "TMP", "TEMP", "TEMPDIR"] do
    if let some raw ← IO.getEnv var then
      if raw.isEmpty then
        throw <| IO.userError s!"REGULA: {var} is set to an empty scratch directory path"
      return System.FilePath.mk raw
  return System.FilePath.mk "/tmp"

def checkRegula (mods : Array Name) : IO (Array Rejection) := do
  let mut admissionErrs : Array Rejection := #[]
  for path in [regulaPinFile, regulaAllowFile] do
    if let some err ← checkCommittedRegularFile path then
      admissionErrs := admissionErrs.push { rule := "REGULA", message := err }
  unless admissionErrs.isEmpty do
    return admissionErrs
  let pin ← readRegulaPin
  let regulaDir ← ensureRegulaDir pin
  let pkg ← CanonicalPosixPath.ofRealPath "REGULA" "resolved package directory" "." false
  let pkgRealStr := pkg.path.toString
  let scratchParent ← CanonicalPosixPath.ofRealPath "REGULA" "scratch parent directory"
    (← resolveScratchParent) true
  if isSameOrSubpath pkg scratchParent then
    throw <| IO.userError
      s!"REGULA: scratch parent directory {scratchParent.path.toString.quote} overlaps target workspace {pkgRealStr.quote}"
  let rawTmpBase ← IO.FS.createTempDir
  let (preSnap, out, postSnap) ←
    try
      let tmpBase ← CanonicalPosixPath.ofRealPath "REGULA" "temporary build directory" rawTmpBase true
      unless tmpBase.path.parent == some scratchParent.path do
        throw <| IO.userError
          s!"REGULA: temporary build directory {tmpBase.path.toString.quote} is not under scratch parent {scratchParent.path.toString.quote}"
      if isSameOrSubpath pkg tmpBase || isSameOrSubpath tmpBase pkg then
        throw <| IO.userError
          s!"REGULA: temporary build directory {tmpBase.path.toString.quote} overlaps target workspace {pkgRealStr.quote}"
      let tarPath := tmpBase.path / "regula.tar"
      let srcDir := tmpBase.path / "src"
      IO.FS.createDir srcDir
      let archOut ← gitIn regulaDir #["archive", "--format=tar", s!"--output={tarPath}", pin.commit]
      unless archOut.exitCode == 0 do
        throw <| IO.userError s!"REGULA: git archive failed in {regulaDir}:\n{archOut.stderr}"
      let tarOut ← IO.Process.output { cmd := "tar", args := #["-xf", tarPath.toString, "-C", srcDir.toString] }
      unless tarOut.exitCode == 0 do
        throw <| IO.userError s!"REGULA: tar extraction failed in {srcDir}:\n{tarOut.stderr}"
      IO.FS.removeFile tarPath
      checkExtractedRegulaTree srcDir
      let preSnap ← snapshotWorkspace
      let out ← IO.Process.output {
        cmd := "lake"
        args := #["exe", "lint", regulaProfile]
        cwd := some srcDir
        env := regulaEnv pkgRealStr
      }
      let postSnap ← snapshotWorkspace
      pure (preSnap, out, postSnap)
    finally
      try
        IO.FS.removeDirAll rawTmpBase
      catch _ => pure ()
  if preSnap != postSnap then
    return #[{ rule := "REGULA", message := "Regula mutated the lean-intent workspace during proof-verdict checking" }]
  let expectedVerdict :=
    s!"regula: proof verdict: pass, which says nothing about what ran during the build, on {pkgRealStr}"
  if out.exitCode == 0 then
    if out.stdout.endsWith "\n" then
      match (out.stdout.splitOn "\n").reverse with
      | "" :: lastLine :: secondLastLine :: _ =>
        if lastLine == expectedVerdict then
          match parseRegulaCoverageLine secondLastLine with
          | some (readMods, readDecls) =>
            if readMods == mods.size && readDecls > 0 then
              return #[]
            return #[{ rule := "REGULA", message :=
              s!"Regula covered {readMods} modules ({readDecls} constants), expected {mods.size} modules and > 0 constants" }]
          | none =>
            return #[{ rule := "REGULA", message :=
              s!"Regula exited 0 without expected module coverage line before verdict; stdout:\n{out.stdout}" }]
        return #[{ rule := "REGULA", message :=
          s!"Regula exited 0 without expected exact final verdict {expectedVerdict.quote}; stdout:\n{out.stdout}" }]
      | _ =>
        return #[{ rule := "REGULA", message :=
          s!"Regula exited 0 with incomplete stdout:\n{out.stdout}" }]
    return #[{ rule := "REGULA", message :=
      s!"Regula exited 0 without trailing newline after verdict; stdout:\n{out.stdout}" }]
  let lines := splitNonEmptyLines (out.stdout ++ "\n" ++ out.stderr)
  if lines.isEmpty then
    return #[{ rule := "REGULA", message := s!"Regula exited with status {out.exitCode}" }]
  return lines.map fun l => { rule := "REGULA", message := l }

def importFunctions : List Name := [``importModules, ``finalizeImport]

def unloadedImport : Name := ``withImportModules

def storedImport : Name := `LeanIntent.Imported.stored

def loadExtsPosition (t : Expr) : Option Nat :=
  go 0 t
where
  go (i : Nat) : Expr → Option Nat
    | .forallE n _ b _ => if n.eraseMacroScopes == `loadExts then some i else go (i + 1) b
    | .mdata _ b => go i b
    | _ => none

def nthForallName? : Expr → Nat → Option Name
  | .mdata _ b, i => nthForallName? b i
  | .forallE n _ _ _, 0 => some n.eraseMacroScopes
  | .forallE _ _ b _, i + 1 => nthForallName? b i
  | _, _ => none

theorem loadExtsPosition_go_eq_some :
    ∀ (t : Expr) (k i : Nat),
      loadExtsPosition.go k t = some i →
      k ≤ i ∧ nthForallName? t (i - k) = some `loadExts
  | .forallE n _ b _, k, i, h => by
    unfold loadExtsPosition.go at h
    by_cases hn : n.eraseMacroScopes == `loadExts
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [nthForallName?, beq_iff_eq.mp hn]
    · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hk, hnth⟩ := loadExtsPosition_go_eq_some b (k + 1) i h
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]
      exact ⟨by omega, by simpa [nthForallName?] using hnth⟩
  | .mdata _ b, k, i, h => by
    simpa [loadExtsPosition.go, nthForallName?] using loadExtsPosition_go_eq_some b k i h
  | .bvar _, _, _, h | .fvar _, _, _, h | .mvar _, _, _, h | .sort _, _, _, h
  | .const _ _, _, _, h | .app _ _, _, _, h | .lam _ _ _ _, _, _, h
  | .letE _ _ _ _ _, _, _, h | .lit _, _, _, h | .proj _ _ _, _, _, h => by
    simp [loadExtsPosition.go] at h

theorem loadExtsPosition_eq_some {t : Expr} {i : Nat} (h : loadExtsPosition t = some i) :
    nthForallName? t i = some `loadExts := by
  simpa using (loadExtsPosition_go_eq_some t 0 i h).2

def importChoices (env : Environment) : Except String (List (Name × Option Nat)) := do
  let again := "read the rule LOADED again from this Lean's source"
  let choices ← importFunctions.foldlM (init := []) fun acc f => do
    let some ci := env.find? f
      | throw s!"{f} is not declared under this Lean: {again}"
    let some i := loadExtsPosition ci.type
      | throw s!"{f} takes no parameter named loadExts under this Lean: {again}"
    return (f, some i) :: acc
  unless env.contains unloadedImport do
    throw s!"{unloadedImport} is not declared under this Lean: {again}"
  return (unloadedImport, none) :: choices

theorem importChoices_eq_ok {env : Environment} {choices : List (Name × Option Nat)}
    (h : importChoices env = .ok choices) :
    choices.lookup unloadedImport = some none ∧
    env.contains unloadedImport = true ∧
    ∀ f ∈ importFunctions, ∃ ci i,
      env.find? f = some ci ∧ nthForallName? ci.type i = some `loadExts ∧
      choices.lookup f = some (some i) := by
  unfold importChoices importFunctions unloadedImport at h
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure] at h
  cases h1 : env.find? ``importModules <;> simp [h1] at h
  rename_i ci1
  cases hp1 : loadExtsPosition ci1.type <;> simp [hp1] at h
  rename_i i1
  cases h2 : env.find? ``finalizeImport <;> simp [h2] at h
  rename_i ci2
  cases hp2 : loadExtsPosition ci2.type <;> simp [hp2] at h
  rename_i i2
  cases hc : env.contains ``withImportModules <;> simp [hc] at h
  subst h
  refine ⟨by simp [unloadedImport, List.lookup], hc, ?_⟩
  intro f hf
  simp only [importFunctions, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine ⟨ci1, i1, h1, loadExtsPosition_eq_some hp1, ?_⟩
    have h1w : (``importModules == ``withImportModules) = false := beq_false_of_ne (by simp)
    have h12 : (``importModules == ``finalizeImport) = false := beq_false_of_ne (by simp)
    simp [List.lookup, h1w, h12]
  · refine ⟨ci2, i2, h2, loadExtsPosition_eq_some hp2, ?_⟩
    have h2w : (``finalizeImport == ``withImportModules) = false := beq_false_of_ne (by simp)
    simp [List.lookup, h2w]

def importConstFault (choices : List (Name × Option Nat)) (c : Name) (args : List Expr) :
    Bool × Option String :=
  match choices.lookup c with
  | none => (false, none)
  | some none =>
    (true, some s!"names {c}, which leaves every environment extension's state unloaded")
  | some (some i) =>
    if (args[i]?.map (·.consumeMData.isConstOf ``Bool.true)) == some true then (true, none)
    else (true, some s!"names {c} without `loadExts := true` written as its argument")

def scanImports (choices : List (Name × Option Nat)) :
    Expr → List Expr → Bool × Array String → Bool × Array String
  | .app f a, args, st =>
    let st := scanImports choices a [] st
    scanImports choices f (a :: args) st
  | .mdata _ b, args, st =>
    scanImports choices b args st
  | .const c _, args, (names, faults) =>
    match importConstFault choices c args with
    | (false, _) => (names, faults)
    | (true, none) => (true, faults)
    | (true, some msg) => (true, faults.push msg)
  | .lam _ t b _, _, st =>
    scanImports choices b [] (scanImports choices t [] st)
  | .forallE _ t b _, _, st =>
    scanImports choices b [] (scanImports choices t [] st)
  | .letE _ t v b _, _, st =>
    scanImports choices b [] (scanImports choices v [] (scanImports choices t [] st))
  | .proj _ _ b, _, st =>
    scanImports choices b [] st
  | .bvar _, _, st | .fvar _, _, st | .mvar _, _, st | .sort _, _, st | .lit _, _, st => st

def ImportOccurSafe (choices : List (Name × Option Nat)) (c : Name) (args : List Expr) : Prop :=
  match choices.lookup c with
  | none => True
  | some none => False
  | some (some i) => ∃ arg, args[i]? = some arg ∧ arg.consumeMData.isConstOf ``Bool.true = true

def ExprImportsSafe (choices : List (Name × Option Nat)) : Expr → List Expr → Prop
  | .app f a, args => ExprImportsSafe choices a [] ∧ ExprImportsSafe choices f (a :: args)
  | .mdata _ b, args => ExprImportsSafe choices b args
  | .const c _, args => ImportOccurSafe choices c args
  | .lam _ t b _, _ => ExprImportsSafe choices t [] ∧ ExprImportsSafe choices b []
  | .forallE _ t b _, _ => ExprImportsSafe choices t [] ∧ ExprImportsSafe choices b []
  | .letE _ t v b _, _ =>
    ExprImportsSafe choices t [] ∧ ExprImportsSafe choices v [] ∧ ExprImportsSafe choices b []
  | .proj _ _ b, _ => ExprImportsSafe choices b []
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .lit _, _ => True

def NamesImport (choices : List (Name × Option Nat)) : Expr → Prop
  | .app f a => NamesImport choices a ∨ NamesImport choices f
  | .mdata _ b => NamesImport choices b
  | .const c _ => (choices.lookup c).isSome = true
  | .lam _ t b _ => NamesImport choices t ∨ NamesImport choices b
  | .forallE _ t b _ => NamesImport choices t ∨ NamesImport choices b
  | .letE _ t v b _ => NamesImport choices t ∨ NamesImport choices v ∨ NamesImport choices b
  | .proj _ _ b => NamesImport choices b
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => False

theorem scanImports_fst (choices : List (Name × Option Nat)) :
    ∀ (e : Expr) (args : List Expr) (st : Bool × Array String),
      (scanImports choices e args st).1 = true ↔ NamesImport choices e ∨ st.1 = true
  | .app f a, args, st => by
    simp only [scanImports, NamesImport, scanImports_fst choices f (a :: args),
      scanImports_fst choices a []]
    exact ⟨fun | .inl h => .inl (.inr h) | .inr (.inl h) => .inl (.inl h) | .inr (.inr h) => .inr h,
      fun | .inl (.inl h) => .inr (.inl h) | .inl (.inr h) => .inl h | .inr h => .inr (.inr h)⟩
  | .mdata _ b, args, st => by
    simpa [scanImports, NamesImport] using scanImports_fst choices b args st
  | .const c _, args, (names, faults) => by
    simp only [scanImports, NamesImport, importConstFault]
    cases choices.lookup c with
    | none => simp
    | some spec =>
      cases spec with
      | none => simp
      | some i =>
        by_cases h : (args[i]?.map (·.consumeMData.isConstOf ``Bool.true)) == some true <;>
          simp [h]
  | .lam _ t b _, _, st | .forallE _ t b _, _, st => by
    simp only [scanImports, NamesImport, scanImports_fst choices b [],
      scanImports_fst choices t []]
    exact ⟨fun | .inl h => .inl (.inr h) | .inr (.inl h) => .inl (.inl h) | .inr (.inr h) => .inr h,
      fun | .inl (.inl h) => .inr (.inl h) | .inl (.inr h) => .inl h | .inr h => .inr (.inr h)⟩
  | .letE _ t v b _, _, st => by
    simp only [scanImports, NamesImport, scanImports_fst choices b [],
      scanImports_fst choices v [], scanImports_fst choices t []]
    constructor
    · rintro (h | h | h | h)
      · exact .inl (.inr (.inr h))
      · exact .inl (.inr (.inl h))
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h | h) | h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr h))
  | .proj _ _ b, _, st => by
    simpa [scanImports, NamesImport] using scanImports_fst choices b [] st
  | .bvar _, _, st | .fvar _, _, st | .mvar _, _, st | .sort _, _, st | .lit _, _, st => by
    simp [scanImports, NamesImport]

theorem scanImports_snd_size_ge (choices : List (Name × Option Nat)) :
    ∀ (e : Expr) (args : List Expr) (st : Bool × Array String),
      st.2.size ≤ (scanImports choices e args st).2.size
  | .app f a, args, st =>
    Nat.le_trans (scanImports_snd_size_ge choices a [] st)
      (scanImports_snd_size_ge choices f (a :: args) _)
  | .mdata _ b, args, st => scanImports_snd_size_ge choices b args st
  | .const c _, args, (names, faults) => by
    simp only [scanImports, importConstFault]
    cases choices.lookup c with
    | none => exact Nat.le_refl _
    | some spec =>
      cases spec with
      | none => simp
      | some i =>
        by_cases h : (args[i]?.map (·.consumeMData.isConstOf ``Bool.true)) == some true <;>
          simp [h]
  | .lam _ t b _, _, st | .forallE _ t b _, _, st =>
    Nat.le_trans (scanImports_snd_size_ge choices t [] st)
      (scanImports_snd_size_ge choices b [] _)
  | .letE _ t v b _, _, st =>
    Nat.le_trans (scanImports_snd_size_ge choices t [] st)
      (Nat.le_trans (scanImports_snd_size_ge choices v [] _)
        (scanImports_snd_size_ge choices b [] _))
  | .proj _ _ b, _, st => scanImports_snd_size_ge choices b [] st
  | .bvar _, _, st | .fvar _, _, st | .mvar _, _, st | .sort _, _, st | .lit _, _, st =>
    Nat.le_refl _

theorem scanImports_snd_size_eq (choices : List (Name × Option Nat)) :
    ∀ (e : Expr) (args : List Expr) (st : Bool × Array String),
      (scanImports choices e args st).2.size = st.2.size ↔ ExprImportsSafe choices e args
  | .app f a, args, st => by
    have ha := scanImports_snd_size_ge choices a [] st
    have hf := scanImports_snd_size_ge choices f (a :: args) (scanImports choices a [] st)
    have iha := scanImports_snd_size_eq choices a [] st
    have ihf := scanImports_snd_size_eq choices f (a :: args) (scanImports choices a [] st)
    change (scanImports choices f (a :: args) (scanImports choices a [] st)).2.size = st.2.size ↔
      ExprImportsSafe choices a [] ∧ ExprImportsSafe choices f (a :: args)
    constructor
    · intro h; exact ⟨iha.mp (by omega), ihf.mp (by omega)⟩
    · rintro ⟨h1, h2⟩; exact (ihf.mpr h2).trans (iha.mpr h1)
  | .mdata _ b, args, st => by
    simpa [scanImports, ExprImportsSafe] using scanImports_snd_size_eq choices b args st
  | .const c _, args, (names, faults) => by
    simp only [scanImports, ExprImportsSafe, ImportOccurSafe, importConstFault]
    cases choices.lookup c with
    | none => simp
    | some spec =>
      cases spec with
      | none => simp
      | some i =>
        by_cases h : (args[i]?.map (·.consumeMData.isConstOf ``Bool.true)) == some true
        · simp only [h, ↓reduceIte, true_iff]
          cases harg : args[i]? <;> simp_all
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Array.size_push]
          constructor
          · intro heq; omega
          · rintro ⟨arg, harg, htrue⟩
            simp_all
  | .lam _ t b _, _, st | .forallE _ t b _, _, st => by
    have ht := scanImports_snd_size_ge choices t [] st
    have hb := scanImports_snd_size_ge choices b [] (scanImports choices t [] st)
    have iht := scanImports_snd_size_eq choices t [] st
    have ihb := scanImports_snd_size_eq choices b [] (scanImports choices t [] st)
    change (scanImports choices b [] (scanImports choices t [] st)).2.size = st.2.size ↔
      ExprImportsSafe choices t [] ∧ ExprImportsSafe choices b []
    constructor
    · intro h; exact ⟨iht.mp (by omega), ihb.mp (by omega)⟩
    · rintro ⟨h1, h2⟩; exact (ihb.mpr h2).trans (iht.mpr h1)
  | .letE _ t v b _, _, st => by
    have ht := scanImports_snd_size_ge choices t [] st
    have hv := scanImports_snd_size_ge choices v [] (scanImports choices t [] st)
    have hb := scanImports_snd_size_ge choices b []
      (scanImports choices v [] (scanImports choices t [] st))
    have iht := scanImports_snd_size_eq choices t [] st
    have ihv := scanImports_snd_size_eq choices v [] (scanImports choices t [] st)
    have ihb := scanImports_snd_size_eq choices b []
      (scanImports choices v [] (scanImports choices t [] st))
    change (scanImports choices b [] (scanImports choices v [] (scanImports choices t [] st))).2.size = st.2.size ↔
      ExprImportsSafe choices t [] ∧ ExprImportsSafe choices v [] ∧ ExprImportsSafe choices b []
    constructor
    · intro h; exact ⟨iht.mp (by omega), ihv.mp (by omega), ihb.mp (by omega)⟩
    · rintro ⟨h1, h2, h3⟩; exact (ihb.mpr h3).trans ((ihv.mpr h2).trans (iht.mpr h1))
  | .proj _ _ b, _, st => by
    simpa [scanImports, ExprImportsSafe] using scanImports_snd_size_eq choices b [] st
  | .bvar _, _, st | .fvar _, _, st | .mvar _, _, st | .sort _, _, st | .lit _, _, st => by
    simp [scanImports, ExprImportsSafe]

def declExprs (ci : ConstantInfo) : List Expr :=
  ci.type :: (ci.value? (allowOpaque := true)).toList ++
    match ci with
    | .recInfo v => v.rules.map (·.rhs)
    | _ => []

def loadsOf (choices : List (Name × Option Nat)) (ci : ConstantInfo) : Bool × Array String :=
  let (names, faults) := (declExprs ci).foldl (fun st e => scanImports choices e [] st) (false, #[])
  (names, faults.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[])

theorem dedup_isEmpty_iff (xs : Array String) :
    (xs.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[]).isEmpty = true ↔
      xs.isEmpty = true := by
  have aux : ∀ (l : List String) (acc : Array String),
      (l.foldl (fun acc f => if acc.contains f then acc else acc.push f) acc).isEmpty = true ↔
        l = [] ∧ acc.isEmpty = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      split
      · rename_i hmem
        constructor
        · rintro ⟨_, h⟩
          cases acc with
          | mk al =>
            cases al with
            | nil => simp at hmem
            | cons a as => simp at h
        · rintro ⟨h, _⟩; cases h
      · constructor
        · rintro ⟨_, h⟩; simp at h
        · rintro ⟨h, _⟩; cases h
  rw [← Array.foldl_toList, aux]
  cases xs with
  | mk l => simp

theorem foldl_scanImports_fst (choices : List (Name × Option Nat)) (es : List Expr)
    (st : Bool × Array String) :
    (es.foldl (fun st e => scanImports choices e [] st) st).1 = true ↔
      (∃ e ∈ es, NamesImport choices e) ∨ st.1 = true := by
  induction es generalizing st with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, scanImports_fst, List.mem_cons]
    constructor
    · rintro (⟨x, hx, hnx⟩ | h | h)
      · exact .inl ⟨x, .inr hx, hnx⟩
      · exact .inl ⟨e, .inl rfl, h⟩
      · exact .inr h
    · rintro (⟨x, rfl | hx, hnx⟩ | h)
      · exact .inr (.inl hnx)
      · exact .inl ⟨x, hx, hnx⟩
      · exact .inr (.inr h)

theorem foldl_scanImports_snd_size_ge (choices : List (Name × Option Nat)) (es : List Expr)
    (st : Bool × Array String) :
    st.2.size ≤ (es.foldl (fun st e => scanImports choices e [] st) st).2.size := by
  induction es generalizing st with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.le_trans (scanImports_snd_size_ge choices e [] st)
      (ih (scanImports choices e [] st))

theorem foldl_scanImports_snd_size_eq (choices : List (Name × Option Nat)) (es : List Expr)
    (st : Bool × Array String) :
    (es.foldl (fun st e => scanImports choices e [] st) st).2.size = st.2.size ↔
      ∀ e ∈ es, ExprImportsSafe choices e [] := by
  induction es generalizing st with
  | nil => simp
  | cons e es ih =>
    have h1 := scanImports_snd_size_ge choices e [] st
    have h2 := foldl_scanImports_snd_size_ge choices es (scanImports choices e [] st)
    have ih1 := scanImports_snd_size_eq choices e [] st
    have ih2 := ih (scanImports choices e [] st)
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · intro heq x hx
      rcases hx with rfl | hx
      · exact ih1.mp (by omega)
      · exact ih2.mp (by omega) x hx
    · intro hall
      have he := ih1.mpr (hall e (.inl rfl))
      have hes := ih2.mpr (fun x hx => hall x (.inr hx))
      omega

theorem loadsOf_names_iff (choices : List (Name × Option Nat)) (ci : ConstantInfo) :
    (loadsOf choices ci).1 = true ↔ ∃ e ∈ declExprs ci, NamesImport choices e := by
  unfold loadsOf
  simpa using foldl_scanImports_fst choices (declExprs ci) (false, #[])

theorem loadsOf_faults_empty_iff (choices : List (Name × Option Nat)) (ci : ConstantInfo) :
    (loadsOf choices ci).2.isEmpty = true ↔ ∀ e ∈ declExprs ci, ExprImportsSafe choices e [] := by
  unfold loadsOf
  dsimp only
  rw [dedup_isEmpty_iff, Array.isEmpty_iff_size_eq_zero]
  simpa using foldl_scanImports_snd_size_eq choices (declExprs ci) (false, #[])

theorem loadsOf_ok_spec {env : Environment} {choices : List (Name × Option Nat)}
    {ci : ConstantInfo} (hc : importChoices env = .ok choices)
    (hf : (loadsOf choices ci).2.isEmpty = true) :
    (∀ e ∈ declExprs ci, ExprImportsSafe choices e []) ∧
    choices.lookup unloadedImport = some none ∧
    env.contains unloadedImport = true ∧
    ∀ f ∈ importFunctions, ∃ ci_f k,
      env.find? f = some ci_f ∧ nthForallName? ci_f.type k = some `loadExts ∧
      choices.lookup f = some (some k) := by
  obtain ⟨hu, hcon, hfs⟩ := importChoices_eq_ok hc
  exact ⟨(loadsOf_faults_empty_iff choices ci).mp hf, hu, hcon, hfs⟩

def guards : List Name := [`LeanIntent.asking, `LeanIntent.askingIn]

def loadedProof : Name := `LeanIntent.Loaded

def stateless : List Name :=
  [`LeanIntent.Loaded, `LeanIntent.isLoaded, `LeanIntent.asking, `LeanIntent.askingIn,
   `LeanIntent.Cone.lookupIn, `LeanIntent.Cone.checkRecord, `LeanIntent.Cone.firstUnknown,
   `LeanIntent.CodeAudit.relevantIn, `LeanIntent.CodeAudit.importers,
   `LeanIntent.CodeAudit.generatedBy, `LeanIntent.CodeAudit.instMonadEnvEnvM,
   `LeanIntent.Render.stopAt]

partial def holdsEnv (env : Environment) (c : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if c == ``Environment || c == ``Kernel.Environment then return true
  if let some known := (← get)[c]? then return known
  modify (·.insert c false)
  let named : Array Name := match env.find? c with
    | some (.inductInfo v) => v.ctors.foldl (init := #[]) fun acc k =>
        match env.find? k with
        | some ki => acc ++ ki.type.getUsedConstants
        | none => acc
    | some (.defnInfo v) =>
        if v.type.getForallBody.isSort then v.value.getUsedConstants else #[]
    | _ => #[]
  let mut holds := false
  for n in named do
    if ← holdsEnv env n then
      holds := true
      break
  modify (·.insert c holds)
  return holds

def guardedValue : Expr → Bool
  | .lam _ _ b _ | .mdata _ b => guardedValue b
  | e => match e.getAppFn with
    | .const c _ => guards.contains c
    | _ => false

def takesLoaded : Expr → Bool
  | .forallE _ t b _ => t.getAppFn.isConstOf loadedProof || takesLoaded b
  | .mdata _ b => takesLoaded b
  | _ => false

def written (env : Environment) (c : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env c).isSome

def readerFault (env : Environment) (c : Name) (ci : ConstantInfo) : Option String :=
  if written env c then
    let copy := (env.find? (Compiler.mkUnsafeRecName c)).bind (·.value? (allowOpaque := true))
    let outright := ci.type.getUsedConstants.any fun k => k == ``Environment || k == ``Kernel.Environment
    let guarded := (ci.value? (allowOpaque := true)).any guardedValue || copy.any guardedValue
    if stateless.contains c || takesLoaded ci.type || (guarded && !outright) then none
    else if guarded then
      some "begins with the library's guard but is also handed an environment outright, which the guard does not test: it must take a proof of `LeanIntent.Loaded` for that environment"
    else some "is handed an environment and neither begins with `LeanIntent.asking` or `LeanIntent.askingIn` nor takes a proof of `LeanIntent.Loaded`, so it would answer from the state of Lean's environment extensions where that state is not loaded"
  else
    let rec above : Name → Bool
      | .anonymous => false
      | p@(.str q _) | p@(.num q _) =>
        written env p || written env (privateToUserName p) || above q
    if above c.getPrefix then none
    else some "is handed an environment, and no declaration a file writes accounts for it"

unsafe def fileLoads (file libDir out : String) : IO Unit := do
  let files ← trackedLeanFiles
  let mods ← moduleNames files
  let some mod := (files.zip mods).find? (·.1 == file) |>.map (·.2)
    | throw <| IO.userError s!"{file} is not a Lean file Git's index lists here"
  let pre := (← git #["rev-parse", "--show-prefix"]).trimAscii.toString
  initSearchPath (← findSysroot) [libDir]
  let opts := ({} : Options).setBool `Elab.async false
  let (_, s) ← elaborate (pre ++ file) file mod opts "so what it imports cannot be read"
  let env := s.commandState.env
  let declared := env.constants.map₂.toList
  if declared.isEmpty then
    throw <| IO.userError s!"{file}: Lean's frontend shows no declaration of it, so what it imports cannot be read"
  enableInitializersExecution
  let leanEnv ← importModules #[{ module := `Lean.Environment }] {} (loadExts := true)
  let choices ← IO.ofExcept (importChoices leanEnv)
  let mut lines : Array String := #[]
  for (c, ci) in declared do
    let (names, faults) := loadsOf choices ci
    if names && faults.isEmpty then
      lines := lines.push s!"+ {c}"
    for fault in faults do
      lines := lines.push s!"- {c} {fault}"
  let sorted := (lines.map (·.replace "\n" " ")).qsort (· < ·)
  IO.FS.writeFile out (String.join (sorted.toList.map (· ++ "\n")))

def checkToolLoads (libDir : System.FilePath) : IO (Array Rejection) := do
  let reject (message : String) : Rejection := { rule := "LOADED", message }
  let files ← toolFiles
  if files.isEmpty then
    return #[reject "Git's index lists no Lean file under tools/, where this program lies"]
  let out ← IO.FS.createTempDir
  try
    let mut errs : Array Rejection := #[]
    let mut importing := 0
    for h : i in [0:files.size] do
      let report := out / s!"{i}.loads"
      discard <| runSelf #["--loads", files[i], libDir.toString, report.toString]
      for l in ← IO.FS.lines report do
        importing := importing + 1
        if l.startsWith "- " then
          errs := errs.push (reject s!"{files[i]}: {(l.drop 2).toString}")
    if importing == 0 then
      errs := errs.push (reject "no declaration of a Lean file under tools/ is seen to import modules, though this program imports the library's: the rule read nothing")
    return errs
  finally
    IO.FS.removeDirAll out

def allowedUnusedImports : List (Name × Import) :=
  [(`LeanIntent.Print,
    { module := `LeanIntent.Print.Canon, isExported := true, isMeta := false, importAll := false }),
   (`LeanIntentCLI.Main,
    { module := `Lake.DSL, isExported := false, isMeta := false, importAll := false })]

def importSubsumes (a b : Import) : Bool :=
  a.module == b.module && a.isMeta == b.isMeta &&
    (!b.isExported || a.isExported) && (!b.importAll || a.importAll) &&
    ((a.isExported && !b.isExported) || (a.importAll && !b.importAll))

theorem importSubsumes_irrefl (a : Import) : importSubsumes a a = false := by
  cases a with
  | mk _ aa ea _ => cases aa <;> cases ea <;> simp [importSubsumes]

theorem importSubsumes_asymm {a b : Import} (h : importSubsumes a b = true) :
    importSubsumes b a = false := by
  cases a with
  | mk ma aa ea ima =>
    cases b with
    | mk mb ab eb imb =>
      cases aa <;> cases ab <;> cases ea <;> cases eb <;> simp [importSubsumes] at h ⊢

def duplicateImportFaults (hasPrelude : Bool) (imps : Array Import) : Array String := Id.run do
  let mut faults : Array String := #[]
  for h1 : i in [:imps.size] do
    let b := imps[i]
    if !hasPrelude && b.module == `Init && !b.importAll then
      faults := faults.push
        s!"redundant direct import `{b}` (already implicitly imported without `prelude`)"
    let mut dup := false
    for h2 : j in [:i] do
      if imps[j]'(Nat.lt_trans h2.2.1 h1.2.1) == b then
        dup := true
        break
    if dup then
      faults := faults.push s!"duplicate direct import `{b}`"
    else
      for h2 : j in [:imps.size] do
        if j != i && importSubsumes imps[j] b then
          faults := faults.push s!"direct import `{b}` is subsumed by `{imps[j]}`"
          break
  return faults

def checkDuplicateImports (files : Array String) (headers : Array Elab.HeaderSyntax) :
    Array Rejection := Id.run do
  let mut errs : Array Rejection := #[]
  for (f, header) in files.zip headers do
    let withInit := Elab.HeaderSyntax.imports header (includeInit := true)
    let explicit := Elab.HeaderSyntax.imports header (includeInit := false)
    let hasPrelude := withInit.size == explicit.size
    for fault in duplicateImportFaults hasPrelude explicit do
      errs := errs.push { rule := "IMPORTS", message := s!"{f}: {fault}" }
  return errs

structure Bitset where
  toNat : Nat
  deriving Inhabited, DecidableEq

namespace Bitset

def empty : Bitset := ⟨0⟩
def singleton (i : Nat) : Bitset := ⟨1 <<< i⟩
def union (a b : Bitset) : Bitset := ⟨a.toNat ||| b.toNat⟩
def inter (a b : Bitset) : Bitset := ⟨a.toNat &&& b.toNat⟩
def sub (a b : Bitset) : Bitset := ⟨a.toNat ^^^ (a.toNat &&& b.toNat)⟩
def has (s : Bitset) (i : Nat) : Bool := s.toNat.testBit i
def isEmpty (s : Bitset) : Bool := s.toNat == 0

theorem has_union (a b : Bitset) (i : Nat) : (a.union b).has i = (a.has i || b.has i) := by
  simp [has, union, Nat.testBit_or]

theorem has_inter (a b : Bitset) (i : Nat) : (a.inter b).has i = (a.has i && b.has i) := by
  simp [has, inter, Nat.testBit_and]

theorem has_sub (a b : Bitset) (i : Nat) : (a.sub b).has i = (a.has i && !b.has i) := by
  simp only [has, sub, Nat.testBit_xor, Nat.testBit_and]
  cases a.toNat.testBit i <;> cases b.toNat.testBit i <;> rfl

theorem isEmpty_iff (s : Bitset) : s.isEmpty = true ↔ ∀ i, s.has i = false := by
  simp only [isEmpty, beq_iff_eq, has]
  constructor
  · intro h i; simp [h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp [h i]

theorem sub_isEmpty_iff (a b : Bitset) :
    (a.sub b).isEmpty = true ↔ ∀ i, a.has i = true → b.has i = true := by
  rw [isEmpty_iff]
  constructor
  · intro h i ha
    have hi := h i
    rw [has_sub, ha] at hi
    cases hb : b.has i
    · simp [hb] at hi
    · rfl
  · intro h i
    rw [has_sub]
    cases ha : a.has i
    · rfl
    · simp [h i ha]

end Bitset

structure NeedsKind where
  isExported : Bool
  isMeta : Bool
  deriving Inhabited, BEq

namespace NeedsKind

def priv : NeedsKind := ⟨false, false⟩
def pub : NeedsKind := ⟨true, false⟩
def metaPriv : NeedsKind := ⟨false, true⟩
def metaPub : NeedsKind := ⟨true, true⟩
def all : List NeedsKind := [pub, priv, metaPub, metaPriv]

end NeedsKind

structure Needs where
  pub : Bitset := .empty
  priv : Bitset := .empty
  metaPub : Bitset := .empty
  metaPriv : Bitset := .empty
  deriving Inhabited

namespace Needs

def empty : Needs := {}

def get (n : Needs) : NeedsKind → Bitset
  | ⟨true, false⟩ => n.pub
  | ⟨false, false⟩ => n.priv
  | ⟨true, true⟩ => n.metaPub
  | ⟨false, true⟩ => n.metaPriv

def set (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  match k with
  | ⟨true, false⟩ => { n with pub := s }
  | ⟨false, false⟩ => { n with priv := s }
  | ⟨true, true⟩ => { n with metaPub := s }
  | ⟨false, true⟩ => { n with metaPriv := s }

def has (n : Needs) (k : NeedsKind) (i : Nat) : Bool := (n.get k).has i

def unionAt (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  n.set k ((n.get k).union s)

def unionAll (a b : Needs) : Needs :=
  ⟨a.pub.union b.pub, a.priv.union b.priv, a.metaPub.union b.metaPub, a.metaPriv.union b.metaPriv⟩

def availFor (avail : Needs) : NeedsKind → Bitset
  | ⟨true, false⟩ => avail.pub
  | ⟨false, false⟩ => avail.priv.union avail.pub
  | ⟨true, true⟩ => avail.metaPub
  | ⟨false, true⟩ => avail.metaPriv.union avail.metaPub

def uncovered (needs avail : Needs) : Needs :=
  ⟨needs.pub.sub (avail.availFor .pub),
   needs.priv.sub (avail.availFor .priv),
   needs.metaPub.sub (avail.availFor .metaPub),
   needs.metaPriv.sub (avail.availFor .metaPriv)⟩

def isEmpty (n : Needs) : Bool :=
  n.pub.isEmpty && n.priv.isEmpty && n.metaPub.isEmpty && n.metaPriv.isEmpty

def coveredBy (needs avail : Needs) : Bool :=
  (needs.uncovered avail).isEmpty

def coversSome (needs avail : Needs) : Bool :=
  !(needs.pub.inter (avail.availFor .pub)).isEmpty ||
  !(needs.priv.inter (avail.availFor .priv)).isEmpty ||
  !(needs.metaPub.inter (avail.availFor .metaPub)).isEmpty ||
  !(needs.metaPriv.inter (avail.availFor .metaPriv)).isEmpty

theorem availFor_unionAll (a b : Needs) (k : NeedsKind) (i : Nat) :
    ((a.unionAll b).availFor k).has i = ((a.availFor k).has i || (b.availFor k).has i) := by
  cases k with
  | mk e m =>
    cases e <;> cases m <;>
      simp [unionAll, availFor, Bitset.has_union, Bool.or_assoc, Bool.or_left_comm]

theorem has_uncovered (needs avail : Needs) (k : NeedsKind) (i : Nat) :
    (needs.uncovered avail).has k i = (needs.has k i && !(avail.availFor k).has i) := by
  cases k with
  | mk e m =>
    cases e <;> cases m <;>
      simp [has, get, uncovered, NeedsKind.pub, NeedsKind.priv, NeedsKind.metaPub,
        NeedsKind.metaPriv, Bitset.has_sub]

theorem coveredBy_iff (needs avail : Needs) :
    needs.coveredBy avail = true ↔
      ∀ k i, needs.has k i = true → (avail.availFor k).has i = true := by
  simp only [coveredBy, isEmpty, uncovered, Bool.and_eq_true, Bitset.sub_isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ⟨e, m⟩ i h
    cases e <;> cases m
    · exact h2 i h
    · exact h4 i h
    · exact h1 i h
    · exact h3 i h
  · intro h
    exact ⟨⟨⟨fun i hi => h .pub i hi, fun i hi => h .priv i hi⟩,
      fun i hi => h .metaPub i hi⟩, fun i hi => h .metaPriv i hi⟩

theorem coversSome_false_iff (rem cov : Needs) :
    rem.coversSome cov = false ↔
      ∀ k i, rem.has k i = true → (cov.availFor k).has i = false := by
  simp only [coversSome, Bool.or_eq_false_iff, Bool.not_eq_false', Bitset.isEmpty_iff,
    Bitset.has_inter, Bool.and_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ⟨e, m⟩ i hr
    cases e <;> cases m
    · rcases h2 i with h | h
      · exact absurd hr (by simp [has, get, h])
      · exact h
    · rcases h4 i with h | h
      · exact absurd hr (by simp [has, get, h])
      · exact h
    · rcases h1 i with h | h
      · exact absurd hr (by simp [has, get, h])
      · exact h
    · rcases h3 i with h | h
      · exact absurd hr (by simp [has, get, h])
      · exact h
  · intro h
    refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩, fun i => ?_⟩
    · cases hr : rem.pub.has i with
      | false => exact .inl rfl
      | true => exact .inr (h .pub i hr)
    · cases hr : rem.priv.has i with
      | false => exact .inl rfl
      | true => exact .inr (h .priv i hr)
    · cases hr : rem.metaPub.has i with
      | false => exact .inl rfl
      | true => exact .inr (h .metaPub i hr)
    · cases hr : rem.metaPriv.has i with
      | false => exact .inl rfl
      | true => exact .inr (h .metaPriv i hr)

end Needs

def selectKeptGo (needs : Needs) : Needs → List (Bool × Needs) → List Bool × Needs
  | keptCov, [] => ([], keptCov)
  | keptCov, (preKeep, cov) :: rest =>
    let keep := preKeep || (needs.uncovered keptCov).coversSome cov
    let nextCov := if keep then keptCov.unionAll cov else keptCov
    let (ks, finalCov) := selectKeptGo needs nextCov rest
    (keep :: ks, finalCov)

def keptUnion (init : Needs) : List Bool → List (Bool × Needs) → Needs
  | true :: ks, (_, cov) :: xs => keptUnion (init.unionAll cov) ks xs
  | false :: ks, _ :: xs => keptUnion init ks xs
  | _, _ => init

def baseUnion (init : Needs) : List (Bool × Needs) → Needs
  | [] => init
  | (true, cov) :: xs => baseUnion (init.unionAll cov) xs
  | (false, _) :: xs => baseUnion init xs

def selectKept (needs initAvail : Needs) (entries : List (Bool × Needs)) : List Bool :=
  (selectKeptGo needs (baseUnion initAvail entries) entries).1

theorem availFor_foldl_unionAll (xs : List (Bool × Needs)) (acc : Needs) (k : NeedsKind) (i : Nat) :
    ((xs.foldl (fun a (_, c) => a.unionAll c) acc).availFor k).has i = true ↔
      (acc.availFor k).has i = true ∨ ∃ e ∈ xs, (e.2.availFor k).has i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons e xs ih =>
    simp only [List.foldl_cons, ih, Needs.availFor_unionAll, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, h⟩)
      · exact .inl h
      · exact .inr ⟨e, .inl rfl, h⟩
      · exact .inr ⟨y, .inr hy, h⟩
    · rintro (h | ⟨y, rfl | hy, h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr ⟨y, hy, h⟩

theorem availFor_baseUnion (xs : List (Bool × Needs)) (acc : Needs) (k : NeedsKind) (i : Nat) :
    ((baseUnion acc xs).availFor k).has i = true ↔
      (acc.availFor k).has i = true ∨ ∃ c, (true, c) ∈ xs ∧ (c.availFor k).has i = true := by
  induction xs generalizing acc with
  | nil => simp [baseUnion]
  | cons e xs ih =>
    rcases e with ⟨pk, c⟩
    cases pk with
    | false =>
      simp only [baseUnion, ih, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, false_and,
        false_or]
    | true =>
      simp only [baseUnion, ih, Needs.availFor_unionAll, Bool.or_eq_true, List.mem_cons,
        Prod.mk.injEq, true_and]
      constructor
      · rintro ((h | h) | ⟨c', hc', h⟩)
        · exact .inl h
        · exact .inr ⟨c, .inl rfl, h⟩
        · exact .inr ⟨c', .inr hc', h⟩
      · rintro (h | ⟨c', rfl | hc', h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨c', hc', h⟩

theorem selectKeptGo_covers (needs : Needs) (xs : List (Bool × Needs)) (acc : Needs)
    (k : NeedsKind) (i : Nat) (hn : needs.has k i = true)
    (hall : ((xs.foldl (fun a (_, c) => a.unionAll c) acc).availFor k).has i = true) :
    (((selectKeptGo needs acc xs).2).availFor k).has i = true := by
  induction xs generalizing acc with
  | nil => exact hall
  | cons e xs ih =>
    rcases e with ⟨pk, c⟩
    simp only [List.foldl_cons] at hall
    simp only [selectKeptGo]
    cases hk : (pk || (needs.uncovered acc).coversSome c) with
    | true =>
      simp only [↓reduceIte]
      exact ih (acc.unionAll c) hall
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcs : (needs.uncovered acc).coversSome c = false := by
        simp only [Bool.or_eq_false_iff] at hk
        exact hk.2
      have hcov : ((xs.foldl (fun a (_, c') => a.unionAll c') acc).availFor k).has i = true := by
        rw [availFor_foldl_unionAll] at hall ⊢
        rcases hall with h | h
        · rw [Needs.availFor_unionAll, Bool.or_eq_true] at h
          rcases h with ha | hc
          · exact .inl ha
          · cases ha : (acc.availFor k).has i with
            | true => exact .inl rfl
            | false =>
              have hrem : (needs.uncovered acc).has k i = true := by
                rw [Needs.has_uncovered, hn, ha]; rfl
              exact absurd hc (by simp [(Needs.coversSome_false_iff _ _).mp hcs k i hrem])
        · exact .inr h
      exact ih acc hcov

theorem selectKeptGo_snd_eq_keptUnion (needs : Needs) (xs : List (Bool × Needs)) (acc : Needs) :
    (selectKeptGo needs acc xs).2 = keptUnion acc (selectKeptGo needs acc xs).1 xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨pk, c⟩
    simp only [selectKeptGo]
    cases hk : (pk || (needs.uncovered acc).coversSome c) with
    | true =>
      simp only [↓reduceIte, keptUnion]
      exact ih (acc.unionAll c)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, keptUnion]
      exact ih acc

theorem selectKeptGo_preKeep_in_keptUnion (needs : Needs) (xs : List (Bool × Needs))
    (acc1 acc2 : Needs) (k : NeedsKind) (i : Nat)
    (h12 : ∀ j, (acc1.availFor k).has j = true →
      (acc2.availFor k).has j = true ∨ ∃ c, (true, c) ∈ xs ∧ (c.availFor k).has j = true) :
    ((keptUnion acc1 (selectKeptGo needs acc1 xs).1 xs).availFor k).has i = true →
      ((keptUnion acc2 (selectKeptGo needs acc1 xs).1 xs).availFor k).has i = true := by
  induction xs generalizing acc1 acc2 with
  | nil =>
    intro h
    simp only [selectKeptGo, keptUnion] at h ⊢
    rcases h12 i h with ha | ⟨_, hm, _⟩
    · exact ha
    · cases hm
  | cons e xs ih =>
    rcases e with ⟨pk, c⟩
    simp only [selectKeptGo]
    cases hk : (pk || (needs.uncovered acc1).coversSome c) with
    | true =>
      simp only [↓reduceIte, keptUnion]
      apply ih (acc1.unionAll c) (acc2.unionAll c)
      intro j hj
      rw [Needs.availFor_unionAll, Bool.or_eq_true] at hj
      rcases hj with h1 | hc
      · rcases h12 j h1 with h2 | ⟨c', hm, hc'⟩
        · exact .inl (by rw [Needs.availFor_unionAll, h2]; rfl)
        · rcases List.mem_cons.mp hm with heq | hmem
          · cases heq
            exact .inl (by rw [Needs.availFor_unionAll, hc']; simp)
          · exact .inr ⟨c', hmem, hc'⟩
      · exact .inl (by rw [Needs.availFor_unionAll, hc]; simp)
    | false =>
      have hpk : pk = false := by
        simp only [Bool.or_eq_false_iff] at hk
        exact hk.1
      subst hpk
      simp only [Bool.false_eq_true, ↓reduceIte, keptUnion]
      apply ih acc1 acc2
      intro j hj
      rcases h12 j hj with h2 | ⟨c', hm, hc'⟩
      · exact .inl h2
      · rcases List.mem_cons.mp hm with heq | hmem
        · cases heq
        · exact .inr ⟨c', hmem, hc'⟩

theorem selectKept_covers (needs initAvail : Needs) (entries : List (Bool × Needs))
    (hall : needs.coveredBy (entries.foldl (fun a (_, c) => a.unionAll c) initAvail) = true) :
    needs.coveredBy (keptUnion initAvail (selectKept needs initAvail entries) entries) = true := by
  rw [Needs.coveredBy_iff] at hall ⊢
  intro k i hn
  have hbase : ((entries.foldl (fun a (_, c) => a.unionAll c) (baseUnion initAvail entries)).availFor k).has i = true := by
    rw [availFor_foldl_unionAll]
    have h0 := hall k i hn
    rw [availFor_foldl_unionAll] at h0
    rcases h0 with hi | hx
    · exact .inl ((availFor_baseUnion entries initAvail k i).mpr (.inl hi))
    · exact .inr hx
  have hcov := selectKeptGo_covers needs entries (baseUnion initAvail entries) k i hn hbase
  rw [selectKeptGo_snd_eq_keptUnion] at hcov
  exact selectKeptGo_preKeep_in_keptUnion needs entries (baseUnion initAvail entries) initAvail k i
    (fun j hj => (availFor_baseUnion entries initAvail k j).mp hj) hcov

def addTransitiveImps (transImps : Needs) (imp : Import) (j : Nat) (impTransImps : Needs) : Needs := Id.run do
  let mut transImps := transImps
  if imp.isExported && !imp.isMeta then
    transImps := transImps.unionAt .pub (.singleton j) |>.unionAt .pub (impTransImps.get .pub)
  if !imp.isExported && !imp.isMeta then
    transImps := transImps.unionAt .priv (.singleton j) |>.unionAt .priv (impTransImps.get .pub)
    if imp.importAll then
      transImps := transImps.unionAt .priv ((impTransImps.get .pub).union (impTransImps.get .priv))
  if imp.isExported then
    transImps := transImps.unionAt .metaPub (impTransImps.get .metaPub)
    if imp.isMeta then
      transImps := transImps.unionAt .metaPub (.singleton j)
        |>.unionAt .metaPub ((impTransImps.get .pub).union (impTransImps.get .metaPub))
  if !imp.isExported then
    if imp.isMeta then
      transImps := transImps.unionAt .metaPriv (.singleton j)
        |>.unionAt .metaPriv ((impTransImps.get .pub).union (impTransImps.get .metaPub))
    if imp.importAll then
      transImps := transImps.unionAt .metaPriv ((impTransImps.get .metaPub).union (impTransImps.get .metaPriv))
    else
      transImps := transImps.unionAt .metaPriv (impTransImps.get .metaPub)
  return transImps

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    if declName.isStr && (declName.getString!.startsWith "match_" || declName.getString! == "_unsafe_rec") then
      declName.getPrefix
    else declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

def checkOleanFiles (libDir : System.FilePath) (files : Array String) (mods : Array Name) :
    IO (Array Rejection) := do
  let mut errs : Array Rejection := #[]
  for (f, m) in files.zip mods do
    for ext in ["olean", "olean.private"] do
      let p := modToFilePath libDir m ext
      let ok ← try
        let info ← p.symlinkMetadata
        pure (info.type == .file)
      catch _ => pure false
      unless ok do
        errs := errs.push { rule := "IMPORTS", message :=
          s!"{f}: missing built object file {p} for module {m}" }
  return errs

def checkImports (env : Environment) (files : Array String) (mods : Array Name)
    (allFiles : Array String) (allHeaders : Array Elab.HeaderSyntax) : Array Rejection := Id.run do
  let reject (message : String) : Rejection := { rule := "IMPORTS", message }
  let mut errs : Array Rejection := #[]
  unless env.header.isModule do
    return #[reject "imported environment is not in module mode, so public/private import usage cannot be read"]
  if files.isEmpty || files.size != mods.size then
    return #[reject "library file and module lists are empty or misaligned"]
  if allowedUnusedImports.eraseDups.length != allowedUnusedImports.length then
    errs := errs.push (reject "allowedUnusedImports contains duplicate entries")
  let mut headerMap : Std.HashMap String Elab.HeaderSyntax := {}
  for (f, h) in allFiles.zip allHeaders do
    headerMap := headerMap.insert f h
  let nMods := env.header.moduleData.size
  let mut transDeps : Array Needs := #[]
  let mut revPreserve : Bitset := .empty
  for h : i in [:nMods] do
    let md := env.header.moduleData[i]
    if isExtraRevModUse env i then
      revPreserve := revPreserve.union (.singleton i)
    let mut ti : Needs := .empty
    for imp in md.imports do
      match env.getModuleIdx? imp.module with
      | some j =>
        let jn := j.toNat
        if hj : jn < transDeps.size then
          ti := addTransitiveImps ti imp jn transDeps[jn]
        else
          errs := errs.push (reject s!"module {env.header.moduleNames[i]!} imports {imp.module} out of topological order")
      | none =>
        errs := errs.push (reject s!"module {env.header.moduleNames[i]!} imports {imp.module}, which is missing from the loaded environment")
    transDeps := transDeps.push ti
  unless errs.isEmpty do
    return errs
  let indirect := indirectModUseExt.getState env
  let mut reserved : Std.HashSet Name := {}
  for (c, _) in env.constants do
    if isReservedName env c then
      reserved := reserved.insert c
  let getDepConst (ref : Name) : Option Name :=
    if reserved.contains ref then none
    else if ref.isStr && ref.getString!.startsWith "_simp_" then some ref.getPrefix
    else some ref
  let visitExpr (i : Nat) (k : NeedsKind) (e : Expr) (deps : Needs) : Needs :=
    Expr.foldConsts e deps fun c deps => Id.run do
      let mut deps := deps
      if let some c := getDepConst c then
        if let some j := env.getModuleIdxFor? c then
          let k' : NeedsKind := { k with isMeta := k.isMeta && !isDeclMeta' env c }
          if j != i then
            deps := deps.unionAt k' (.singleton j)
            for indMod in indirect[c]?.getD #[] do
              if (transDeps[i]!.availFor k').has indMod then
                deps := deps.unionAt k' (.singleton indMod)
      return deps
  let mut usedAllowlist : Std.HashSet (Name × Import) := {}
  let mut checked := 0
  for (f, m) in files.zip mods do
    let some i := env.getModuleIdx? m
      | errs := errs.push (reject s!"{f}: built module {m} is missing from the imported environment")
        continue
    let md := env.header.moduleData[i]!
    unless md.isModule do
      errs := errs.push (reject s!"{f}: built module {m} was not compiled as a `module`")
      continue
    let some header := headerMap[f]?
      | errs := errs.push (reject s!"{f}: parsed header is missing")
        continue
    let withInit := Elab.HeaderSyntax.imports header (includeInit := true)
    let explicit := Elab.HeaderSyntax.imports header (includeInit := false)
    unless md.imports == withInit do
      errs := errs.push (reject s!"{f}: built .olean imports for {m} do not match the tracked source header")
      continue
    let mut needs : Needs := .empty
    for ci in md.constants do
      let pubCI? := if isPrivateName ci.name then none else (env.setExporting true).find? ci.name
      let kType : NeedsKind := { isExported := pubCI?.isSome, isMeta := isDeclMeta' env ci.name }
      needs := visitExpr i kType ci.type needs
      if let some e := ci.value? (allowOpaque := true) then
        let kVal := if kType.isMeta then kType else
          if pubCI?.any (·.hasValue (allowOpaque := true)) then .pub else .priv
        needs := visitExpr i kVal e needs
      if let .recInfo rv := ci then
        for rule in rv.rules do
          needs := visitExpr i kType rule.rhs needs
    let mut missingExtra := false
    for use in getExtraModUses env i do
      match env.getModuleIdx? use.module with
      | some j =>
        if j != i then
          needs := needs.unionAt { isExported := use.isExported, isMeta := use.isMeta } (.singleton j)
      | none =>
        missingExtra := true
        errs := errs.push (reject s!"{f}: ExtraModUse names {use.module}, which is missing from the loaded environment")
    if missingExtra then
      continue
    for j in [:nMods] do
      if revPreserve.has j then
        for k in NeedsKind.all do
          if transDeps[i]!.has k j then
            needs := needs.unionAt { isExported := false, isMeta := k.isMeta } (.singleton j)
    unless needs.coveredBy transDeps[i]! do
      errs := errs.push (reject s!"{f}: computed dependency needs for {m} are not covered by its transitive imports")
      continue
    let hasPrelude := withInit.size == explicit.size
    let mut initAvail : Needs := .empty
    if !hasPrelude then
      match env.getModuleIdx? `Init with
      | some j =>
        let t0 := addTransitiveImps .empty { module := `Init, isExported := true, isMeta := false } j transDeps[j]!
        initAvail := addTransitiveImps t0 { module := `Init, isExported := true, isMeta := true } j transDeps[j]!
      | none =>
        errs := errs.push (reject s!"{f}: implicit prelude module `Init` is missing from the loaded environment")
        continue
    let mut covs : Array Needs := #[]
    let mut missingImp := false
    for imp in explicit do
      match env.getModuleIdx? imp.module with
      | some j => covs := covs.push (addTransitiveImps .empty imp j transDeps[j]!)
      | none =>
        missingImp := true
        errs := errs.push (reject s!"{f}: direct import `{imp}` is missing from the loaded environment")
    if missingImp then
      continue
    let mut entries : List (Bool × Needs) := []
    for h1 : idx in [:explicit.size] do
      let imp := explicit[idx]
      let mut without := initAvail
      for idx2 in [:explicit.size] do
        if idx2 != idx then
          without := without.unionAll covs[idx2]!
      let preKeep := imp.importAll || !needs.coveredBy without
      entries := entries ++ [(preKeep, covs[idx]!)]
    let kept := (selectKept needs initAvail entries).toArray
    for h1 : idx in [:explicit.size] do
      if !kept[idx]! then
        let imp := explicit[idx]
        if allowedUnusedImports.contains (m, imp) then
          usedAllowlist := usedAllowlist.insert (m, imp)
        else
          errs := errs.push (reject s!"{f}: unused direct import `{imp}`")
    checked := checked + 1
  if checked == 0 then
    errs := errs.push (reject "no library module was checked for unused imports")
  for (m, imp) in allowedUnusedImports do
    unless usedAllowlist.contains (m, imp) do
      errs := errs.push (reject
        s!"allowlisted unused import ({m}, `{imp}`) is unnecessary or absent: remove it from allowedUnusedImports")
  return errs

unsafe def check (opts : CheckOpts) : IO (Array Rejection) := do
  let config ← checkConfig
  unless config.isEmpty do
    return config
  let files ← libraryFiles
  if files.isEmpty then
    return #[{ rule := "LEAN-BUILD", message := "Git's index lists no Lean file of the library" }]
  let cli ← cliFiles
  let pkg ← loadConfig
  let mods ← moduleNames files
  let cliMods ← moduleNames cli
  let selected ← checkModules pkg files mods cli cliMods
  unless selected.isEmpty do
    return selected
  let builtFiles := files ++ cli
  let builtMods := mods ++ cliMods
  let allFiles ← trackedLeanFiles
  let allHeaders ← readHeaders allFiles
  let notModules := checkModuleFiles allFiles allHeaders
  unless notModules.isEmpty do
    return notModules
  let dupImports := checkDuplicateImports allFiles allHeaders
  let built ← build builtFiles
  unless built.isEmpty do
    return built
  let missingOleans ← checkOleanFiles pkg.leanLibDir builtFiles builtMods
  unless missingOleans.isEmpty do
    return missingOleans ++ dupImports
  let codes ← checkCodes pkg.leanLibDir mods
  let commentErrs ← checkComments opts
  let regulaErrs ← checkRegula mods
  let toolLoads ← checkToolLoads pkg.leanLibDir
  initSearchPath (← findSysroot) [pkg.leanLibDir]
  enableInitializersExecution
  let imps := (builtMods.map fun m => { module := m : Import }).push { module := `Std.Internal.UV.System }
  let env ← withImporting do
    let (_, s) ← importModulesCore imps (isExported := true) |>.run
    let s := s.markAllExported
    finalizeImport s imps {} (leakEnv := true) (loadExts := true) (isModule := true)
  let importErrs := dupImports ++ checkImports env builtFiles builtMods allFiles allHeaders
  let choices ← IO.ofExcept (importChoices env)
  let pureIdxs := mods.filterMap env.getModuleIdx?
  let builtIdxs := builtMods.filterMap env.getModuleIdx?
  let mut errs : Array Rejection := #[]
  let mut audited := 0
  let mut compiled : Array Name := #[]
  let mut storedImports := false
  let mut holders : Std.HashMap Name Bool := {}
  let mut readers : Array Name := #[]
  let mut seenBuilt : Std.HashSet Name := {}
  for idx in builtIdxs do
    if let some md := env.header.moduleData[idx.toNat]? then
      for c in md.constNames do
        if !seenBuilt.contains c && env.getModuleIdxFor? c == some idx then
          if let some ci := env.constants.find? c then
            seenBuilt := seenBuilt.insert c
            let mod := env.header.modules[idx.toNat]!.module
            errs := errs ++ (← auditConstant env mod c ci)
            let (names, faults) := loadsOf choices ci
            if c == storedImport then
              storedImports := names
            else
              for fault in faults do
                errs := errs.push { rule := "LOADED", message := s!"{mod}: {c} {fault}" }
            if pureIdxs.contains idx then
              audited := audited + 1
              if ci matches .defnInfo _ | .opaqueInfo _ then
                let mut handed := false
                for k in ci.type.getUsedConstants do
                  let (holds, known) := (holdsEnv env k).run holders
                  holders := known
                  if holds then
                    handed := true
                    break
                if handed then
                  if written env c then
                    readers := readers.push c
                  if let some fault := readerFault env c ci then
                    errs := errs.push { rule := "READERS", message := s!"{mod}: {c} {fault}" }
              if (IR.findEnvDecl env c).isSome then
                compiled := compiled.push c
  if readers.isEmpty then
    errs := errs.push { rule := "READERS", message :=
      "no declaration a library file writes is seen to be handed an environment, though its readers are: the rule read nothing" }
  for c in stateless do
    unless readers.contains c do
      errs := errs.push { rule := "READERS", message :=
        s!"the rule excepts {c}, which no library file declares as a declaration handed an environment: read the rule's exceptions again" }
  if audited == 0 then
    errs := errs.push { rule := "AXIOMS", message := "the library's modules declare no constant" }
  unless storedImports do
    errs := errs.push { rule := "LOADED", message :=
      s!"the library declares no {storedImport} that imports modules, the one declaration the rule lets import without loading the extensions' state: read the rule's exception again" }
  return errs ++ checkProcess env compiled ++ importErrs ++ codes ++ commentErrs ++ regulaErrs ++ toolLoads

def checkUsage : String :=
  "usage: lean --run tools/check.lean [--base-ref <ref>] | --list-forbidden-tests | --tests | --loads <file> <libDir> <out> | --comments [<file>]"

def parseCheckArgs (args : List String) : Except String CheckOpts :=
  go args {}
where
  go (rest : List String) (opts : CheckOpts) : Except String CheckOpts := do
    match rest with
    | [] => return opts
    | "--base-ref" :: ref :: tl =>
      if opts.baseRef?.isSome then
        throw "duplicate --base-ref option"
      go tl { opts with baseRef? := some (← BaseRef.parse ref) }
    | ["--base-ref"] =>
      throw "missing value after --base-ref"
    | arg :: _ =>
      throw s!"unknown option or argument {arg.quote}\n{checkUsage}"

inductive MainCommand where
  | listForbiddenTests
  | loads (file libDir out : String)
  | comments (file? : Option String)
  | check (opts : CheckOpts)

def parseMainArgs (args : List String) : Except String MainCommand :=
  match args with
  | ["--list-forbidden-tests"] => .ok .listForbiddenTests
  | ["--tests"] => .ok .listForbiddenTests
  | ["--loads", file, libDir, out] => .ok (.loads file libDir out)
  | ["--comments"] => .ok (.comments none)
  | ["--comments", file] => .ok (.comments (some file))
  | _ =>
    match parseCheckArgs args with
    | .ok opts => .ok (.check opts)
    | .error e => .error e

theorem parseMainArgs_listForbiddenTests_iff (args : List String) :
    parseMainArgs args = .ok .listForbiddenTests ↔
      args = ["--list-forbidden-tests"] ∨ args = ["--tests"] := by
  constructor
  · intro h
    unfold parseMainArgs at h
    split at h
    · exact .inl rfl
    · exact .inr rfl
    · cases h
    · cases h
    · cases h
    · cases hc : parseCheckArgs args <;> simp [hc] at h
  · rintro (rfl | rfl) <;> simp [parseMainArgs]

end Check

public unsafe def main (args : List String) : IO UInt32 := do
  let cmd ← match Check.parseMainArgs args with
    | .ok c => pure c
    | .error e => throw <| IO.userError e
  match cmd with
  | .listForbiddenTests =>
    for t in ← Check.projectTests do
      IO.println t
    return 0
  | .loads file libDir out =>
    Check.fileLoads file libDir out
    return 0
  | .comments file? =>
    Check.listComments file?
    return 0
  | .check opts =>
    let errs ← Check.check opts
    for e in errs do
      IO.println s!"[{e.rule}] {e.message}"
    return if errs.isEmpty then 0 else 1
