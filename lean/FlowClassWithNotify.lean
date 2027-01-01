import FlowClassWithTrap

/-! A reflected handler logs before forwarding. A custom or invalid
    handler intercepts only has. Revocation preempts every callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def notifyAt (i : ObjectId) (m : Method) (k : Key) : Built (notify i m k) := by
  apply read.follow
  intro s
  cases find i s.wrappers with
  | none => exact result (none : Option V)
  | some link =>
    dsimp only
    cases link.off with
    | true =>
      apply (fault (A := Option V) .revoked).follow
      intro v
      exact result v
    | false =>
      apply (inspectAt fun w => find link.handler w.handlers).follow
      intro h
      cases h with
      | empty => exact result (none : Option V)
      | invalid =>
        cases m with
        | has => exact fault .nonCallable
        | _ => exact result (none : Option V)
      | custom fn =>
        cases m with
        | has =>
          apply (record (.trap .has i link.handler link.target k)).follow
          intro _
          exact customHas fn link k
        | _ => exact result (none : Option V)
      | reflect methods =>
        dsimp only
        cases methods.find? (fun p => decide (p.method = m)) with
        | none => exact fault (.forbidden m)
        | some entry =>
          apply (record (.trap m i link.handler link.target k)).follow
          intro _
          apply (requireSome (label k)).follow
          intro text
          apply (logText entry.log (entry.title ++ text)).follow
          intro _
          exact result (none : Option V)

def forwarded (i : ObjectId) (m : Method) (k : Key) : Built (forward i m k) := by
  apply (notifyAt i m k).follow
  intro answer
  cases answer with
  | none => exact result ()
  | some => exact refuse

end JsProof.Test262.ProxyWith.ScopeFlow
