import FlowClassProxyLinkSurface

/-! The instanceof walk calls the same getPrototypeOf plan at each
    parent. Nested trap effects are visible to subsequent lookups. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def walk (expected : ObjectId) : Nat → ObjectId → Work
  | 0,_ => .blocked "prototype walk exhausted"
  | n+1,i =>
    next (method i .get) fun v =>
    fetch (asProto v) fun
      | none => result (flag false)
      | some p => if p == expected then result (flag true) else walk expected n p

theorem walked (expected fuel i s) :
    Same (walk expected fuel i) s (ProxyPrototype.walk expected fuel s i) := by
  induction fuel generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [walk,ProxyPrototype.walk]
    apply (method_effect i .get s).then_do
    intro v t
    apply Same.fetch
    intro opt
    cases opt with
    | none => rfl
    | some p =>
      dsimp only
      cases p == expected with
      | true => rfl
      | false => exact ih p t

def instanceOf (x ctor : String) : Work :=
  (idOf [] x).bind fun i =>
  (idOf [] ctor).bind fun c =>
  .read fun s =>
  fetch (find c s.actors) fun expected => walk expected (s.heap.nodes.length + 1) i

theorem instance_effect (x ctor s) :
    Same (instanceOf x ctor) s (ProxyPrototype.instanceOf s x ctor) := by
  rw [instanceOf,ProxyPrototype.instanceOf]
  apply Same.from_query (identity_effect [] x s)
  intro i
  apply Same.from_query (identity_effect [] ctor s)
  intro c
  rw [Same,Flow.Linear.effect]
  apply Same.fetch
  exact fun _ => walked ..

def expression : Expr → Work
  | .data a => (term [] a).bind result
  | .proxy target handler =>
    (term [] target).bind fun v => (wrap handler v).bind result
  | .handler m => (register [(m,.getterThrows)]).bind fun i => result (.object i)
  | .request req => applyRequest req
  | .instanceOf x ctor => instanceOf x ctor

theorem expr_effect (e s) : Same (expression e) s (evaluate s e) := by
  cases e with
  | data a =>
    rw [expression,evaluate]
    apply Same.from_value (term_effect [] a s)
    exact fun _ _ => rfl
  | proxy x r =>
    rw [expression,evaluate]
    apply Same.from_value (term_effect [] x s)
    intro v t
    apply Same.from_value (wrap_effect r v t)
    exact fun _ _ => rfl
  | handler => rfl
  | request => exact applied ..
  | instanceOf => exact instance_effect ..

theorem expression_iff {e s r es t} :
    Finished (expression e) s r es t ↔ Evaluated s e (r,es,t) :=
  (expr_effect e s).trace.trans evaluate_iff

end JsProof.Test262.ProxyPrototype.LinkFlow
