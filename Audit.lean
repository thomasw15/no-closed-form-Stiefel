import Stiefel
import Lean.Util.CollectAxioms

/-!
A failed dependency check is a compilation error. The allowlist comprises
the three standard foundational axioms used by Lean and mathlib.
-/

#check Stiefel.theorem_3_1
#check Stiefel.no_uniform_tower
#print axioms Stiefel.theorem_3_1
#print axioms Stiefel.no_uniform_formula
#print axioms Stiefel.no_uniform_tower
#print axioms Stiefel.Branch.inverse_excluded

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if (`Stiefel).isPrefixOf name then
      modules := modules + 1
      for decl in mod.constNames do
        count := count + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} depends on the unapproved axiom {ax}"
  if count == 0 then throwError "No project declarations were inspected."
  logInfo m!"Axiom audit passed for {count} declarations in {modules} modules."
