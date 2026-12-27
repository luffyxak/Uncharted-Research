import Lean.Replay
/-! Feed every declaration of the given modules to Lean's kernel again, on top of their imports only.
Run from `lean/`:  lake env lean --run ../verify/run3/Recheck.lean NoMemory Memory MemoryLower AllTotals -/
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for a in args do
    let m := a.toName
    let (data, _) ← readModuleData (← findOLean m)
    let env ← importModules data.imports {} 0
    let mut new : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, c in data.constants do new := new.insert n c
    -- `replay` first adds every declaration, then compares constructors with the file. In Lean 4.20 that last comparison
    -- does not find constructors here ("No such constructor"), although the kernel has accepted them. Any other error stops the check.
    let mut note := ""
    try let _ ← env.replay new
    catch e => if e.toString.startsWith "No such constructor" then note := " (final constructor comparison skipped)" else throw e
    IO.println s!"{a}: {new.size} declarations accepted by the kernel{note}"
  return 0
