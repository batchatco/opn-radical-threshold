import Lean
import RadicalThreshold

open Lean Elab Command

/-- Check that the exported theorem entails the statement without any project definitions. -/
example (N : ℕ) (h : N.Perfect) :
    UniqueFactorizationMonoid.radical N ^ 122 ≤ 2^100049 * N^73 :=
  RadicalThreshold.radical_bound N h

#print axioms RadicalThreshold.radical_bound
#check RadicalThreshold.radical_bound

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut main := false
  -- Each local proof module is a sibling of this file. Check declarations
  -- by their defining module, including private and generated declarations.
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  for file in ← dir.readDir do
    if file.path.extension != some "lean" || file.fileName == "AxiomAudit.lean" then continue
    let some stem := file.path.fileStem | throwError "Invalid source name {file.fileName}"
    let some idx := env.getModuleIdx? stem.toName | throwError "Missing import {stem}"
    modules := modules + 1
    for c in env.header.moduleData[idx.toNat]!.constants do
      let n := c.name
      if c.isUnsafe || c.isPartial then throwError "Unsafe or partial declaration {n}"
      let bad := (← collectAxioms n).filter (fun a => !allowed.contains a)
      unless bad.isEmpty do throwError "{n} depends on {bad}"
      count := count + 1
      if c.isTheorem then thms := thms + 1
      if n == `RadicalThreshold.radical_bound && c.isTheorem then main := true
  unless main do throwError "Missing theorem RadicalThreshold.radical_bound"
  unless modules == 19 && count == 673 && thms == 596 do
    throwError "Release counts changed. Found {modules} modules, {count} declarations and {thms} theorem-kind constants."
  logInfo m!"Checked {modules} modules, {count} declarations, including {thms} theorem-kind constants. Allowed axioms {allowed}."
