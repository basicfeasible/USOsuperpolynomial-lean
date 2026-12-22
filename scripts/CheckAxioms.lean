import USOsuperpolynomial
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Run with `lake env lean scripts/CheckAxioms.lean`.

Executable audit: these are checks on the Lean environment, not additional
axioms or mathematical hypotheses. Every declaration owned by a module of this
project (including private helpers) is checked; any axiom other than `propext`,
`Classical.choice` and `Quot.sound` (this includes `sorryAx`) is rejected.
-/

open Lean Elab Command

/-- Reject every axiom beyond Lean's standard classical foundation. -/
def auditDecl (decl : Name) : CommandElabM Unit := do
  let _ ← getConstInfo decl
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in ← collectAxioms decl do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom {axiomName} in {decl}"

run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  for (decl, _) in env.constants do
    if let some index := env.getModuleIdxFor? decl then
      let owner := env.header.moduleNames[index]!
      if owner.toString.startsWith "USOsuperpolynomial." || owner == `USOsuperpolynomial then
        auditDecl decl
        checked := checked + 1
  unless checked > 0 do
    throwError "No project declarations found; import USOsuperpolynomial before auditing"
  logInfo m!"Axiom audit passed for all {checked} imported project declarations"
