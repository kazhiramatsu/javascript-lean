import Test262EnumerateProxyRead

/-!
Build the ordinary target before the handler and proxy. Closing a target
after construction updates that same object. The only trap is a closed
function. A successful body evaluation supplies its fresh array or thrown
object, with the exact post-heap, to the generic live-proxy dispatch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EnumerateProxy
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open JsProof.Test262.Enumerate (API Input Atom Command World Context Trace)
structure Slots where
  target : ObjectId
  fn : ObjectId
  handler : ObjectId
  proxy : ObjectId
  deriving Repr

def construct (h : World) (p : Program) : Option (Slots × World) := do
  let (.object target,h) ← p.target.eval h | none
  let (handler,h) := h.allocate {}
  let (fn,h) := Test262.Enumerate.newFunction h none
  let o ← h.node handler
  let h := h.setNode handler (o.put (key "ownKeys") (.fresh (.object fn)))
  let (proxy,h) := h.allocate {}
  let h ← Test262.Enumerate.update h p.receiver true (.object proxy)
  let h ← match p.prevent with
    | none => pure h
    | some x => do
      let i ← Test262.Enumerate.resolve h x
      guard (decide (i = target))
      let (.normal true,t) ← Integrity.ordinary.prevent h i | none
      pure t
  return (⟨target,fn,handler,proxy⟩,h)

inductive Reply where
  | array (id : ObjectId) (values : List V)
  | raised (id : ObjectId)
  deriving Repr

def Body.evaluate (h : World) : Body → Option (Reply × World)
  | .fail =>
    let (id,t) := h.allocate {}
    some (.raised id,t)
  | .labels values => do
    let (.object id,t) ← Test262.Enumerate.Input.eval h (.array (values.map some)) | none
    let xs ← Test262.Enumerate.dense t (.object id)
    return (.array id xs,t)

def Reply.convert : Reply → Objects.Completion (List Key)
  | .raised id => .throwValue (.object id)
  | .array _ values => match ProxyEffects.keys values with
    | some xs => .normal xs
    | none => .typeError

def method (h : World) (handler : ObjectId) : Option ObjectId := do
  let o ← h.node handler
  let .object f ← Test262.Enumerate.data o (key "ownKeys") | none
  return f

def validate (p : Program) (s : Slots) (h : World) : Bool :=
  decide (s.target ≠ s.proxy) && decide (method h s.handler = some s.fn) &&
  decide (Test262.Enumerate.resolve h p.receiver = some s.proxy) &&
  (h.node s.target).isSome

structure Call where
  slots : Slots
  start : World
  result : Reply
  after : World
  deriving Repr

def prepare (p : Program) (h : World) : Option Call := do
  let (s,u) ← construct h p
  guard (validate p s u)
  let (result,t) ← p.body.evaluate u
  return ⟨s,u,result,t⟩

-- The expression language has only one live proxy. The handler has no
-- other trap properties, and the inherited intrinsics are unchanged.
def Call.hooks (c : Call) : Proxies.Hooks Context :=
  {Proxies.inert with
    link := fun _ i =>
      if i = c.slots.proxy then .live c.slots.target c.slots.handler else .ordinary
    lookup := fun h handler which => match which with
      | .keys => (.normal (method h handler),h)
      | _ => (.normal none,h)
    keys := fun h f receiver target =>
      if f = c.slots.fn ∧ receiver = c.slots.handler ∧ target = c.slots.target then
        (c.result.convert,c.after)
      else (.throwValue .undef,h)}

def Call.ops (c : Call) : Objects.Enumerate.Ops Context :=
  Objects.Enumerate.proxied Test262.Enumerate.factory c.hooks
    Test262.Enumerate.call Test262.Enumerate.box

def Call.invoke (c : Call) (m : API) :=
  Objects.Enumerate.run c.ops c.start m (.object c.slots.proxy)

def finish (c : Call) (trace : Trace) (expected : Check) : Option World := do
  let t := trace.heap
  match expected,trace.result with
  | .typeError,.typeError => return t
  | .raised,.throwValue (.object actual) =>
    let .raised id := c.result | none
    guard (decide (actual = id))
    return t
  | .length x expected,.normal id =>
    let t ← Test262.Enumerate.update t x true (.object id)
    Test262.Enumerate.same t (← Test262.Enumerate.length t (.object id)) expected
  | .compare expected,.normal id => Test262.Enumerate.compare t (.object id) expected
  | _,_ => none

structure Report where
  call : Call
  trace : Trace
  finalState : World
  deriving Repr

def Program.run (p : Program) : Option Report := do
  let h ← Test262.Enumerate.execute Test262.Enumerate.initial p.setup
  let c ← prepare p h
  let trace ← c.invoke p.method
  return ⟨c,trace,← finish c trace p.expected⟩

def Program.check (p : Program) : Bool := p.run.isSome
end JsProof.Test262.EnumerateProxy
