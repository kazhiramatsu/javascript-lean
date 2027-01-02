import FlowClassRegExpStatementRecover

/-! The reference postcondition names the flags but leaves the callback
    table unconstrained. Adding one entry preserves that postcondition
    and contradicts exact replay of the same result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

def extraCallback (r : Realm) : Realm :=
  {r with scope.callbacks := (0,.error) :: r.scope.callbacks}

theorem allowed_extra {h p i r} (ok : Evaluated h p i r) :
    Evaluated h p i (extraCallback r) := by
  obtain ⟨u,q,decl,entered,script,all⟩ := ok
  exact ⟨u,q,decl,⟨entered.constructorRead,entered.prototype,entered.fresh,entered.initialized,
    entered.receiver,entered.flags,entered.frame⟩,script,all⟩

theorem scope_gap {h p i r} (ok : run h p = some (i,r)) :
    Evaluated h p i (extraCallback r) ∧
    ∀ strict, ¬ Trace strict p h (produced i) (extraCallback r) := by
  refine ⟨allowed_extra (evaluated ok),?_⟩
  intro strict ran
  have contra := Option.some.inj ((exact_iff.mp ran).symm.trans ok)
  have length := congrArg (fun x => x.2.scope.callbacks.length) contra
  exact Nat.succ_ne_self _ length

end JsProof.Test262.RegExpStatement.StatementFlow
