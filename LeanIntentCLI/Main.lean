module

import Lake.DSL
import Lake.Load.Package
import LeanIntent.CodeAudit
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read
import LeanIntent.Required.Lake
import LeanIntent.Required.Read
import LeanIntentCLI.Format
import LeanIntentCLI.Scaffold

open Lean
open LeanIntent
open LeanIntentCLI

namespace LeanIntentCLI.Driver

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def readLakeEnvVar (dir : System.FilePath) (var : String) : IO String := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["env", "printenv", var]
    cwd := some dir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake env printenv {var} failed in {dir}:\n{out.stderr}"
  return out.stdout.trimAscii.toString

def findSysrootAt (dir : System.FilePath) : IO System.FilePath := do
  let out ← IO.Process.output {
    cmd := "lean"
    args := #["--print-prefix"]
    cwd := some dir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lean --print-prefix failed in {dir}:\n{out.stderr}"
  let raw := out.stdout.trimAscii.toString
  if raw.isEmpty then
    throw <| IO.userError s!"lean --print-prefix returned empty sysroot in {dir}"
  return System.FilePath.mk raw

def loadPackageAt (dir : System.FilePath) : IO Lake.Package := do
  let realDir ← IO.FS.realPath dir
  let sysroot ← findSysrootAt realDir
  let lean ← Lake.LeanInstall.get sysroot
  let lake := Lake.LakeInstall.ofLean lean
  let elan? ← Lake.findElanInstall?
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok env => pure env
    | .error e => throw <| IO.userError e
  let leanPath := realDir / "lakefile.lean"
  let tomlPath := realDir / "lakefile.toml"
  let (relConfigFile, configLang?) ←
    if ← leanPath.pathExists then
      pure ("lakefile.lean", some Lake.ConfigLang.lean)
    else if ← tomlPath.pathExists then
      pure ("lakefile.toml", some Lake.ConfigLang.toml)
    else
      throw <| IO.userError s!"no lakefile.lean or lakefile.toml found in {realDir}"
  let some pkg ← (Lake.loadPackage {
    lakeEnv, wsDir := realDir, relConfigFile, configLang?
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {realDir / relConfigFile}"
  return pkg

def queryLibModules (dir : System.FilePath) (libName : Name) : IO (Array Name) := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["query", "--json", s!"@/{libName}:modules"]
    cwd := some dir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake query failed for {libName} in {dir}:\n{out.stderr}"
  match Required.Read.queryModules out.stdout with
  | .ok ms => return ms
  | .error err => throw <| IO.userError s!"invalid lake module list for {libName}: {err}"

def resolveLibs (pkg : Lake.Package) (requested : List Name) : IO (List Name) := do
  if !requested.isEmpty then
    return requested
  let defaults := pkg.defaultTargets.toList.filter fun t => pkg.leanLibs.any (·.name == t)
  if !defaults.isEmpty then
    return defaults
  let allLibs := pkg.leanLibs.toList.map (·.name)
  if allLibs.isEmpty then
    throw <| IO.userError s!"no Lean library targets declared in {pkg.dir}"
  return allLibs

def queryAllBuiltModules (dir : System.FilePath) (libs : List Name) : IO (Array Name) := do
  let mut acc : Array Name := #[]
  for lib in libs do
    let ms ← queryLibModules dir lib
    for m in ms do
      unless acc.contains m do
        acc := acc.push m
  if acc.isEmpty then
    throw <| IO.userError s!"no built modules discovered in {dir}"
  return acc

def buildCombinedSearchPath (dir : System.FilePath) (parent? : Option System.FilePath) :
    IO (System.FilePath × System.SearchPath) := do
  let sysroot := System.FilePath.mk (← readLakeEnvVar dir "LEAN_SYSROOT")
  let specPath := System.SearchPath.parse (← readLakeEnvVar dir "LEAN_PATH")
  let parentPath ← match parent? with
    | some p => pure (System.SearchPath.parse (← readLakeEnvVar p "LEAN_PATH"))
    | none => pure []
  let mut combined : List System.FilePath := []
  for entry in specPath ++ parentPath do
    unless combined.contains entry do
      combined := combined ++ [entry]
  return (sysroot, combined)

def runExecutableChild (sysroot : System.FilePath) (searchPath : System.SearchPath)
    (payload : String) : IO String := do
  let app ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := app.toString
    args := #["--internal-worker-executable"]
    env := #[
      ("LEAN_SYSROOT", some sysroot.toString),
      ("LEAN_PATH", some (System.SearchPath.toString searchPath))
    ]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr payload
  stdin.flush
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  unless code == 0 do
    let detail := stderr.trimAscii.toString
    throw <| IO.userError (if detail.isEmpty then stdout.trimAscii.toString else detail)
  return stdout

def hasDeclRange (env : Environment) (c : Name) : Bool :=
  (declRangeExt.find? (level := .exported) env c).isSome ||
    (declRangeExt.find? (level := .server) env c).isSome ||
    (declRangeExt.find? (level := .private) env c).isSome

def isInductiveAux (env : Environment) (ci : ConstantInfo) : Bool :=
  if hasDeclRange env ci.name then
    false
  else if isAuxRecursor env ci.name || isNoConfusion env ci.name then
    true
  else
    match ci.name with
    | .str parent last =>
      match env.find? parent with
      | some (.inductInfo _) =>
        last == "noConfusionType" || last == "ctorIdx" || last == "ctorElimType"
      | some (.ctorInfo _) =>
        (ci matches .thmInfo _) &&
          (last == "inj" || last == "injEq" || last == "sizeOf_spec")
      | _ =>
        match parent with
        | .str ind "brecOn" =>
          isAuxRecursor env parent &&
            (env.find? ind matches some (.inductInfo _)) &&
            (last == "go" || last == "eq")
        | _ => false
    | _ => false

def implDeclsOfModules (env : Environment) (implModules : List Name) : CoreM (List Name) := do
  let mut acc : List Name := []
  for modName in implModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError "excluded implementation module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let mut modCount := 0
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
        let userName := privateToUserName ci.name
        if env.isProjectionFn ci.name ||
            (!hasDeclRange env ci.name && userName.isInternalDetail) ||
            isInductiveAux env ci then
          pure ()
        else
          unless (env.find? ci.name).isSome do
            throwError "implementation constant {ci.name} from {modName} is missing from environment"
          acc := ci.name :: acc
          modCount := modCount + 1
      | _ => pure ()
    if modCount == 0 then
      throwError "no implementation declarations found in excluded module {modName}"
  return acc.reverse

def collectBuiltCodeAuditRoots (env : Environment) (built : Array Name) : List Name := Id.run do
  let privEnv := env.setExporting false
  let mut seen : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  for m in built do
    if let some idx := privEnv.getModuleIdx? m then
      if let some md := privEnv.header.moduleData[idx.toNat]? then
        for c in md.constNames do
          if !seen.contains c && privEnv.getModuleIdxFor? c == some idx then
            seen := seen.insert c
            roots := roots.push c
  return roots.toList

def auditBuiltAxioms (built : Array Name) : CoreM (Nat × Array String) := do
  let env ← getEnv
  let mut errs : Array String := #[]
  let mut checked := 0
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | errs := errs.push s!"built module {modName} is not imported in environment"
        continue
    let some modData := env.header.moduleData[modIdx.toNat]?
      | errs := errs.push s!"missing moduleData for {modName}"
        continue
    for ci in modData.constants do
      checked := checked + 1
      if ci matches .axiomInfo _ then
        errs := errs.push s!"{modName}: disallowed axiom declaration {ci.name}"
      let axioms ← collectAxioms ci.name
      for ax in axioms do
        unless allowedAxioms.contains ax do
          errs := errs.push s!"{modName}: {ci.name} depends on disallowed axiom {ax}"
  return (checked, errs)

def joinNormalized (dir : System.FilePath) (child : String) : System.FilePath :=
  if dir.toString == "/" then
    System.FilePath.mk ("/" ++ child)
  else
    dir / child

def normalizeInitDir (raw : String) : Except String (System.FilePath × List System.FilePath) := do
  if raw.isEmpty then
    throw "path is empty"
  if raw.contains '\x00' then
    throw "path contains NUL byte"
  if raw.startsWith "//" then
    throw "path starts with '//'"
  if raw == "/" then
    return (System.FilePath.mk "/", [System.FilePath.mk "/"])
  let cleaned := match raw.dropSuffix? "/" with
    | some s => s.toString
    | none => raw
  if cleaned == "." then
    return (System.FilePath.mk ".", [System.FilePath.mk "."])
  let isAbs := cleaned.startsWith "/"
  let body := if isAbs then (cleaned.drop 1).toString else cleaned
  let segs := body.splitOn "/"
  if segs.any (fun s => s.isEmpty || s == "." || s == "..") then
    throw "path must be normalized without empty, '.', or '..' segments"
  match segs with
  | [] => throw "path has no components"
  | first :: rest =>
    let p0 := if isAbs then "/" ++ first else first
    let rec go (acc : List System.FilePath) (cur : String) :
        List String → System.FilePath × List System.FilePath
      | [] => (System.FilePath.mk cur, (System.FilePath.mk cur :: acc).reverse)
      | seg :: tl => go (System.FilePath.mk cur :: acc) (cur ++ "/" ++ seg) tl
    return go [] p0 rest

def checkDirNotSymlink (dir : System.FilePath) : IO (Option String) := do
  let info? ← try
    some <$> dir.symlinkMetadata
  catch
    | .noFileOrDirectory .. => pure none
    | e => return some s!"cannot inspect {dir}: {e}"
  match info? with
  | none => return none
  | some info =>
    if info.type == .dir then return none
    else return some s!"{dir} exists and is not a regular directory (refusing to traverse symlink or file)"

def checkInitDirs (dirs : List System.FilePath) : IO (Option String) := do
  for p in dirs do
    if let some err ← checkDirNotSymlink p then
      return some err
  return none

def ensureInitDirs (dirs : List System.FilePath) : IO (Option String) := do
  for p in dirs do
    let existing? ← try
      some <$> p.symlinkMetadata
    catch
      | .noFileOrDirectory .. => pure none
      | e => return some s!"cannot inspect {p}: {e}"
    match existing? with
    | some info =>
      unless info.type == .dir do
        return some s!"{p} exists and is not a regular directory (refusing to traverse symlink or file)"
    | none =>
      try
        IO.FS.createDir p
      catch
        | .alreadyExists .. =>
          let raced ← try p.symlinkMetadata catch e =>
            return some s!"cannot inspect {p} after concurrent creation: {e}"
          unless raced.type == .dir do
            return some s!"{p} exists and is not a regular directory (refusing to traverse symlink or file)"
        | e =>
          return some s!"failed to create directory {p}: {e}"
      let created ← try p.symlinkMetadata catch e =>
        return some s!"cannot inspect {p} after creation: {e}"
      unless created.type == .dir do
        return some s!"{p} is not a regular directory after creation (refusing to traverse symlink or file)"
  return none

def resolveInitParentDir (targetDir : System.FilePath) : IO (Option System.FilePath) := do
  if targetDir.toString.startsWith "/" then
    return targetDir.parent
  let cwd ← IO.FS.realPath "."
  if targetDir == System.FilePath.mk "." then
    return cwd.parent
  return (joinNormalized cwd targetDir.toString).parent

def checkInitFile (p : System.FilePath) (force : Bool) : IO (Option String) := do
  let info? ← try
    some <$> p.symlinkMetadata
  catch
    | .noFileOrDirectory .. => pure none
    | e => return some s!"cannot inspect {p}: {e}"
  match info? with
  | none => return none
  | some info =>
    if info.type != .file then
      return some s!"{p} is not a regular file (refusing to overwrite symlink or directory)"
    else if !force then
      return some s!"{p} already exists (pass --force to overwrite)"
    else
      return none

def runInit (opts : InitOpts) : IO UInt32 := do
  unless Required.isPart opts.specLib.toList do
    IO.eprintln s!"init refused: invalid --spec-lib {opts.specLib.quote}"
    return 1
  let rawTarget : String :=
    match opts.dir? with
    | some d => d
    | none => if opts.isolated then "specification" else "."
  let (targetDir, prefixes) ← match normalizeInitDir rawTarget with
    | .ok res => pure res
    | .error e =>
      IO.eprintln s!"init refused: invalid directory {rawTarget.quote}: {e}"
      return 1
  let specDir := joinNormalized targetDir opts.specLib
  let dirChain := prefixes ++ [specDir]
  if let some err ← checkInitDirs dirChain then
    IO.eprintln s!"init refused: {err}"
    return 1
  let starterPath := joinNormalized specDir "Starter.lean"
  let files : List (System.FilePath × String) ←
    if opts.isolated then
      let parentDir? ← resolveInitParentDir targetDir
      let parentPkg? ← match parentDir? with
        | none => pure none
        | some parentDir =>
          if (← (joinNormalized parentDir "lakefile.lean").pathExists) ||
              (← (joinNormalized parentDir "lakefile.toml").pathExists) then
            try
              let pkg ← loadPackageAt parentDir
              pure (some pkg.baseName.toString)
            catch _ => pure none
          else
            pure none
      pure
        [ (joinNormalized targetDir "lean-toolchain", renderToolchainFile)
        , (joinNormalized targetDir ".gitignore", renderGitignoreFile)
        , (joinNormalized targetDir "lakefile.toml",
            renderIsolatedLakefile opts.project.toString opts.specLib opts.rev parentPkg?)
        , (starterPath, renderStarterModule opts.specLib opts.project opts.ownersLog?) ]
    else
      pure [(starterPath, renderStarterModule opts.specLib opts.project opts.ownersLog?)]
  for (p, _) in files do
    if let some err ← checkInitFile p opts.force then
      IO.eprintln s!"init refused: {err}"
      return 1
  if let some err ← ensureInitDirs dirChain then
    IO.eprintln s!"init refused: {err}"
    return 1
  for (p, content) in files do
    if let some err ← checkInitFile p opts.force then
      IO.eprintln s!"init refused: {err}"
      return 1
    IO.FS.writeFile p content
  if opts.isolated then
    IO.println s!"Initialized isolated lean-intent specification package in {targetDir}:"
    for (p, _) in files do
      IO.println s!"  wrote {p}"
    IO.println ""
    IO.println "Next steps:"
    IO.println s!"  1. Build:  (cd {targetDir} && lake build --wfail)"
    IO.println s!"  2. Render: lean-intent render {opts.specLib}.Starter.starterExplained --dir {targetDir}"
    match opts.ownersLog? with
    | some owner =>
      IO.println s!"  3. Confirm: lean-intent answer --deliverable {opts.specLib}.Starter.starterDeliverable --target restatement --project {opts.project.toString} --id confirm-1 --date 2026-01-01 --words \"Confirmed.\" --by {owner.toString} --verdict confirmed --dir {targetDir}"
      IO.println s!"  4. Check:  lean-intent check --require-confirmation --dir {targetDir}"
    | none =>
      IO.println s!"  3. Check:  lean-intent check --dir {targetDir}"
  else
    IO.println s!"Initialized starter specification module at {starterPath}."
    IO.println ""
    IO.println "Add this dependency to lakefile.toml if not already present:"
    IO.println (renderRequireSnippet opts.rev)
    IO.println ""
    IO.println "Next steps:"
    IO.println "  1. Build:  lake build --wfail"
    IO.println s!"  2. Render: lean-intent render {opts.specLib}.Starter.starterExplained --dir {targetDir}"
    match opts.ownersLog? with
    | some owner =>
      IO.println s!"  3. Confirm: lean-intent answer --deliverable {opts.specLib}.Starter.starterDeliverable --target restatement --project {opts.project.toString} --id confirm-1 --date 2026-01-01 --words \"Confirmed.\" --by {owner.toString} --verdict confirmed --dir {targetDir}"
      IO.println s!"  4. Check:  lean-intent check --require-confirmation --dir {targetDir}"
    | none =>
      IO.println s!"  3. Check:  lean-intent check --dir {targetDir}"
  return 0

unsafe def runCheck (opts : CheckOpts) : IO UInt32 := do
  let specDir := System.FilePath.mk opts.dir
  let parentDir? := opts.parent?.map System.FilePath.mk
  let specPkg ← loadPackageAt specDir
  let parentPkg? ← parentDir?.mapM loadPackageAt
  let libs ← resolveLibs specPkg opts.libs
  let built ← queryAllBuiltModules specDir libs
  let (sysroot, searchPath) ← buildCombinedSearchPath specDir parentDir?
  initSearchPath sysroot searchPath
  enableInitializersExecution
  let mut importNames : Array Name := built
  for m in opts.excludeModules do
    unless importNames.contains m do
      importNames := importNames.push m
  let imps : Array Import := importNames.map fun m => { module := m, importAll := true }
  let env ← importModules imps {} (loadExts := true) (level := .private)
  let exesPkg := parentPkg?.getD specPkg
  let exes := Execution.lakeExecutables exesPkg
  let ctx : Core.Context :=
    { fileName := "<lean-intent-check>", fileMap := default, initHeartbeats := ← IO.getNumHeartbeats }
  let transport := runExecutableChild sysroot searchPath
  let ((findings, delivCount, confCount?, implCount, awaitCount, reqCount, auditCount, execCount, axCount), _) ←
    (Meta.MetaM.run' (do
      let mut allFindings : Array String := #[]
      let delivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
      if !opts.excludeModules.isEmpty || !opts.excludeDecls.isEmpty then
        let modDecls ← implDeclsOfModules (← getEnv) opts.excludeModules
        let excluded := modDecls ++ opts.excludeDecls
        for d in delivs do
          let (recName, _, _) ← Confirmation.Read.deliverableParts d
          try
            Cone.requireIndependent recName excluded
          catch err =>
            allFindings := allFindings.push s!"[CONE] {← err.toMessageData.toString}"
      let auditCount ←
        if ((← getEnv).getModuleIdxFor? ``LeanIntent.Ty.Stands).isSome then
          match collectBuiltCodeAuditRoots (← getEnv) built with
          | [] =>
            allFindings := allFindings.push "[CODES] the built modules declare no constant to audit"
            pure 0
          | first :: rest =>
            try
              let outcome ← CodeAudit.audit first rest
              for line in CodeAudit.report outcome do
                allFindings := allFindings.push s!"[CODES] {line}"
            catch err =>
              allFindings := allFindings.push s!"[CODES] {← err.toMessageData.toString}"
            pure (rest.length + 1)
        else
          pure 0
      let ownersLogs ← Confirmation.Read.declaredIn built ``LeanIntent.OwnersLog
      let confCount? ←
        if shouldRunConfirmation opts.requireConfirmation ownersLogs.size then
          let confirmed ← Confirmation.Read.check built
          for f in confirmed.findings do
            allFindings := allFindings.push s!"[CONFIRMATION] {formatConfirmationFinding f}"
          pure (some confirmed.counted.length)
        else
          pure none
      let implemented ← Implementation.Read.check built
      for f in implemented.findings do
        allFindings := allFindings.push s!"[IMPLEMENTATION] {formatImplementationFinding f}"
      if opts.noAwaiting then
        for (d, v, reason) in implemented.awaiting do
          allFindings := allFindings.push s!"[IMPLEMENTATION] deliverable {d} still awaits implementation ({v}): {reason}"
      let required ← Required.Read.check built (Required.lakePackageId specPkg)
      for f in required.findings do
        allFindings := allFindings.push s!"[REQUIRED] {formatRequiredFinding f}"
      if opts.noAwaiting then
        for (v, reason) in required.deferredO2Run do
          allFindings := allFindings.push s!"[REQUIRED] {v} still defers O2Run: {reason}"
      let executed ←
        if opts.strict then
          Execution.Read.checkStrictWith built exes (Execution.Read.inspectVia transport) (exempt := opts.exempt)
        else
          Execution.Read.checkWith built exes (Execution.Read.inspectVia transport) (strict := false)
      for f in executed.findings do
        allFindings := allFindings.push s!"[EXECUTION] {formatExecutionFinding f}"
      let (axCount, axErrs) ← auditBuiltAxioms built
      for e in axErrs do
        allFindings := allFindings.push s!"[AXIOMS] {e}"
      pure (allFindings, delivs.size, confCount?, implemented.implementations.length,
        implemented.awaiting.length, required.theorems.length, auditCount,
        executed.reached.length, axCount)
      : Meta.MetaM (Array String × Nat × Option Nat × Nat × Nat × Nat × Nat × Nat × Nat))).toIO ctx { env }
  if findings.isEmpty then
    IO.println (formatCheckSummary built.size delivCount confCount? implCount awaitCount reqCount auditCount execCount axCount)
    return 0
  for msg in findings do
    IO.eprintln msg
  return 1

unsafe def loadModulesEnv (dir : System.FilePath) (libs : List Name) (modules : List Name) :
    IO (Environment × Array Name) := do
  let pkg ← loadPackageAt dir
  let mods ←
    if !modules.isEmpty then
      pure modules.toArray
    else
      let resolvedLibs ← resolveLibs pkg libs
      queryAllBuiltModules dir resolvedLibs
  let (sysroot, searchPath) ← buildCombinedSearchPath dir none
  initSearchPath sysroot searchPath
  enableInitializersExecution
  let imps : Array Import := mods.map fun m => { module := m, importAll := true }
  let env ← importModules imps {} (loadExts := true) (level := .private)
  return (env, mods)

unsafe def runRender (opts : RenderOpts) : IO UInt32 := do
  let (env, mods) ← loadModulesEnv (System.FilePath.mk opts.dir) opts.libs opts.modules
  let ctx : Core.Context := { fileName := "<lean-intent-render>", fileMap := default }
  let (text, _) ← (Meta.MetaM.run' (do
    if opts.checked then
      Confirmation.Read.renderChecked mods opts.decl
    else
      Render.renderExplanation opts.decl (if opts.exact then .exact else .readable)
    : Meta.MetaM String)).toIO ctx { env }
  IO.print text
  return 0

unsafe def runAnswer (opts : AnswerOpts) : IO UInt32 := do
  let (env, _) ← loadModulesEnv (System.FilePath.mk opts.dir) opts.libs opts.modules
  let ctx : Core.Context := { fileName := "<lean-intent-answer>", fileMap := default }
  let (text, _) ← (Meta.MetaM.run' (
    Confirmation.Read.answerStatement opts.deliverable opts.question opts.project opts.id
      opts.date opts.source ⟨opts.principal, opts.delegation?⟩ opts.verdict
    : Meta.MetaM String)).toIO ctx { env }
  IO.print text
  return 0

def runWorkerExecutable : IO UInt32 := do
  let extraPaths := match ← IO.getEnv "LEAN_PATH" with
    | some raw => System.SearchPath.parse raw
    | none => []
  initSearchPath (← findSysroot) extraPaths
  Execution.Read.runExecutableWorker
  return 0

end LeanIntentCLI.Driver

public unsafe def main (args : List String) : IO UInt32 := do
  try
    match LeanIntentCLI.parseArgs args with
    | .error err =>
      IO.eprintln err
      return 2
    | .ok .help =>
      IO.println LeanIntentCLI.usageText
      return 0
    | .ok .version =>
      IO.println s!"lean-intent {LeanIntentCLI.cliVersion} (Lean {Lean.versionString})"
      return 0
    | .ok .workerExecutable =>
      LeanIntentCLI.Driver.runWorkerExecutable
    | .ok (.init opts) =>
      LeanIntentCLI.Driver.runInit opts
    | .ok (.check opts) =>
      LeanIntentCLI.Driver.runCheck opts
    | .ok (.render opts) =>
      LeanIntentCLI.Driver.runRender opts
    | .ok (.answer opts) =>
      LeanIntentCLI.Driver.runAnswer opts
  catch err =>
    IO.eprintln s!"lean-intent: {err}"
    return 1
