module

import LeanIntent.CodeAudit
meta import LeanIntent.CodeAudit

open Lean

public unsafe def main (args : List String) : IO UInt32 := do
  try
    let mods := args.toArray.map String.toName
    if mods.isEmpty || mods.any (·.isAnonymous) then
      throw <| IO.userError "usage: lean --run tools/codes.lean <module>..."
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
    let mut seen : Std.HashSet Name := {}
    let mut rootsArr : Array Name := #[]
    for m in mods do
      if let some idx := env.getModuleIdx? m then
        if let some md := env.header.moduleData[idx.toNat]? then
          for c in md.constNames do
            if !seen.contains c && env.getModuleIdxFor? c == some idx then
              seen := seen.insert c
              rootsArr := rootsArr.push c
    let roots := rootsArr.toList
    let first :: rest := roots
      | IO.println "the modules declare no constant to audit"
        return 1
    let o ← ((LeanIntent.CodeAudit.audit first rest).run' : CoreM _).toIO'
      { fileName := "<codes>", fileMap := default, initHeartbeats := ← IO.getNumHeartbeats }
      { env }
    let lines := LeanIntent.CodeAudit.report o
    for l in lines do
      IO.println l
    return if lines.isEmpty then 0 else 1
  catch e =>
    try IO.eprintln s!"tools/codes.lean could not run: {e}" catch _ => pure ()
    return 2
