import FlowClassTrapFrameFields

/-! Route all thirteen methods. Inherited operations retain the original
    receiver. A constructor's argument list precedes newTarget validation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def select : Request → Code Operation
  | .read x link => .read fun s => fetch (link.resolve s) fun k =>
    (receiver x k).bind fun i => .done (.read k i)
  | .write x link v => .read fun s => fetch (link.resolve s) fun k =>
    (term (topLevel s) v).bind fun z =>
    (receiver x k).bind fun i => .done (.write k z i)
  | .has x link child => .read fun s => fetch (link.resolve s) fun k =>
    if child then (direct x).bind fun _ => .done (.has k)
    else (receiver x k).bind fun _ => .done (.has k)
  | .remove x link => (direct x).bind fun _ => .read fun s =>
    fetch (link.resolve s) fun k => .done (.remove k)
  | .own x link => (direct x).bind fun _ => .read fun s =>
    fetch (link.resolve s) fun k => .done (.own k)
  | .define x link d => (direct x).bind fun _ => .read fun s =>
    fetch (link.resolve s) fun k => fetch (s.idOf d) fun i =>
    (fields i).bind fun attrs => .done (.define k attrs)
  | .keys x which => (direct x).bind fun _ => .done (.keys which)
  | .proto x => (direct x).bind fun _ => .done .proto
  | .reparent x y => (direct x).bind fun _ => .read fun s =>
    fetch (s.idOf y) fun i => .done (.reparent i)
  | .extensible x => (direct x).bind fun _ => .done .extensible
  | .prevent x => (direct x).bind fun _ => .done .prevent
  | .apply x context args => (direct x).bind fun _ => .read fun s =>
    (term (topLevel s) context).bind fun self =>
    (terms (topLevel s) args).bind fun vs => .done (.apply self vs)
  | .construct x args ctor => (direct x).bind fun _ => .read fun s =>
    (terms (topLevel s) args).bind fun vs =>
    match ctor with
    | none => .done (.construct vs s.proxy)
    | some y => fetch (s.idOf y) fun i =>
      insist (i == s.proxy || (s.fn i).isSome) (.done (.construct vs i))

theorem route_read (req s) : Reads s (select req) (route s req) := by
  cases req with
  | read x link =>
    rw [select,route]
    apply Reads.fetch
    intro k
    exact (receiver_read x k s).map
  | write x link a =>
    rw [select,route]
    apply Reads.fetch
    intro k
    apply (term_read s (topLevel s) a).bind
    intro v
    exact (receiver_read x k s).map
  | has x link child =>
    rw [select,route]
    apply Reads.fetch
    intro k
    cases child with
    | true => exact (direct_read x s).map
    | false => exact (receiver_read x k s).map
  | remove x link | own x link | reparent x link =>
    rw [select,route]
    apply (direct_read x s).bind
    intro _
    apply Reads.fetch
    intro k
    rfl
  | define x link d =>
    rw [select,route]
    apply (direct_read x s).bind
    intro _
    apply Reads.fetch
    intro k
    apply Reads.fetch
    intro i
    exact (fields_read i s).map
  | keys x _ | proto x | extensible x | prevent x =>
    rw [select,route]
    apply (direct_read x s).bind
    intro _
    rfl
  | apply x context args =>
    rw [select,route]
    apply (direct_read x s).bind
    intro _
    apply (term_read s (topLevel s) context).bind
    intro self
    exact (terms_read s (topLevel s) args).map
  | construct x args ctor =>
    rw [select,route]
    apply (direct_read x s).bind
    intro _
    apply (terms_read s (topLevel s) args).bind
    intro vs
    cases ctor with
    | none => rfl
    | some y =>
      apply Reads.fetch
      intro i
      apply Reads.insist
      rfl

end JsProof.Test262.ProxyCall.TrapFlow
