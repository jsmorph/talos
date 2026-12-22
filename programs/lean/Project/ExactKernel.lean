import Lean

namespace Project

open Lean Meta Elab Tactic in
/-- Check conversion in the kernel.  The elaborator reduces large Nat
comparisons by recursion when a projected store contains symbolic bytes. -/
scoped elab "exact_kernel " t:term : tactic => withMainContext do
  let proof ← elabTerm t none
  let lem ← mkAuxTheorem (← getMainTarget) proof
  closeMainGoal `exact_kernel lem

end Project
