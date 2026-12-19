-- Run from lean/Surfaces with lake env lean ../../presentations/ProofSize.lean
-- Record external references in local types and bodies without expanding library proofs.
import Surfaces.Eff.StrictInputs
import Lean

open Lean
partial def traceLocal (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some idx := env.getModuleIdxFor? n | return
  modify (·.insert n)
  unless (`Surfaces).isPrefixOf env.header.moduleNames[idx.toNat]! do return
  let some info := env.checked.get.find? n | return
  let visit (e : Expr) := e.getUsedConstants.forM (traceLocal env)
  visit info.type
  match info with
  | .defnInfo v => visit v.value
  | .thmInfo v => visit v.value
  | .opaqueInfo v => visit v.value
  | .inductInfo v => v.ctors.forM (traceLocal env)
  | _ => pure ()

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let (_, decls) := (traceLocal env ``Surfaces.Eff.Strict.nef).run {}
  let mut mods : NameSet := {}
  for n in decls do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if (`Surfaces).isPrefixOf m then mods := mods.insert m
  -- Count whole files, including unrelated declarations, comments and blank lines.
  let mut total : Nat := 0
  for groupName in [`Surfaces.Red, `Surfaces.Eff] do
    let mut files : Nat := 0
    let mut lines : Nat := 0
    for m in mods do
      unless groupName.isPrefixOf m do continue
      let file := (m.toString.replace "." "/") ++ ".lean"
      let src ← IO.FS.readFile file
      files := files + 1
      lines := lines + (src.splitOn "\n").length - (if src.endsWith "\n" then 1 else 0)
    logInfo m!"{groupName}: {files} files, {lines} lines"
    total := total + lines
  logInfo m!"Strict.nef reaches declarations in {mods.size} local files containing {total} lines."
  -- Count distinct declarations (including instances) by their defining module.
  for library in [`Mathlib, `TauCeti] do
    let mut modules : NameSet := {}
    let mut count : Nat := 0
    for n in decls do
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      unless library.isPrefixOf m do continue
      modules := modules.insert m
      count := count + 1
    logInfo m!"{library}: {count} distinct declarations from {modules.size} modules."
