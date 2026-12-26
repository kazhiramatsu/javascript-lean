import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma

/-! Check a closed equality by kernel reduction. Like `decide +kernel`, we
ask the kernel to check an auxiliary theorem immediately. The evidence
is just `Eq.refl rhs`. The two sides must be definitionally equal, even
for tokens or syntax trees with no DecidableEq instance. We avoid doing
the same reduction once in the elaborator and again in the kernel. -/

namespace JsProof.Test262

open Lean Meta Elab Tactic in
elab "kernel_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let some (_, _, rhs) := t.eq? | throwError "expected equality"
  if t.hasFVar || t.hasMVar || t.hasLevelParam then
    throwError "expected closed equality"
  let lemmaName ← mkAuxLemma [] t (← mkEqRefl rhs)
  goal.assign (mkConst lemmaName)
  replaceMainGoal []

end JsProof.Test262
