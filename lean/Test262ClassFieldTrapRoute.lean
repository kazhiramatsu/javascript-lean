import Test262ClassFieldTrapLog

/-!
A single live proxy, an ordinary handler with a data method and an
ordinary target. Trap retrieval is repeated on each operation. Only
defineProperty is supplied, so reads forward to the original target
while retaining the proxy receiver. Callback failure is fail-closed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open Objects.ClassDefinition (Pending Start fillVia FilledVia)
open JsProof.Test262.Runtime (Lexeme)
open CompoundAccess (plain)

open Objects.Properties (Fields)

structure Route where
  receiver : ObjectId
  target : ObjectId
  handler : ObjectId
  fn : ObjectId

def Route.link (r : Route) (_ : World) (i : ObjectId) : Proxies.Link :=
  if i = r.receiver then .live r.target r.handler else .ordinary

def Route.select (r : Route) (h : World) (handler : ObjectId) : Proxies.Method →
    Outcome State (Option ObjectId)
  | .define =>
    if ObjectBox.read h handler (key "defineProperty") = some (.object r.fn) ∧
        ObjectBox.callable h r.fn = true then
      (.normal (some r.fn),h)
    else (.typeError,h)
  | .read =>
    if ObjectBox.read h handler (key "get") = some .undef then (.normal none,h)
    else (.typeError,h)
  | _ => (.typeError,h)

def Route.dispatch (r : Route) : Proxies.Hooks State :=
  {Proxies.inert with link := r.link,lookup := r.select}

def invoke (body : Option Log) (h : World) (a : Args) (fields : Fields) :
    Option (Outcome State Bool) := do
  match body with
  | some log => log.run h a fields
  | none =>
    let (.throwValue err,t) ← CompoundAccess.raiseError .harness h | none
    return (.throwValue err,t)

def Route.call (r : Route) (body : Option Log) (h : World) (fn self target : ObjectId)
    (k : Key) (fields : Fields) : Outcome State Bool :=
  if fn = r.fn ∧ self = r.handler ∧ target = r.target then
    let (desc,t) := attributes h fields
    (invoke body t ⟨target,k,desc⟩ fields).getD (.typeError,t)
  else (.typeError,h)

def Route.hooks (r : Route) (body : Option Log) : Integrity.Proxy.Hooks State where
  base := r.dispatch
  prevent h _ _ _ := (.typeError,h)
  extensible h _ _ _ := (.typeError,h)
  define := r.call body

variable {r : Route} {h t : World} {body : Option Log} {k : Key} {v : V}

theorem Route.live (r : Route) (h : World) :
    r.dispatch.link h r.receiver = .live r.target r.handler := by
  dsimp only [dispatch,link]
  rw [ite_eq_left rfl]

theorem Route.ordinary (different : r.target ≠ r.receiver) (h : World) :
    r.dispatch.link h r.target = .ordinary := by
  dsimp only [Route.dispatch,Route.link]
  rw [ite_eq_right different]

def Ready (r : Route) (h : World) :=
  ObjectBox.read h r.handler (key "defineProperty") = some (.object r.fn) ∧
  ObjectBox.callable h r.fn = true

theorem route (different : r.target ≠ r.receiver) (ready : Ready r h)
    (body : Option Log) (k : Key) (fields : Fields) :
    Integrity.Proxy.define (r.hooks body) h r.receiver k fields =
      Integrity.Proxy.finishDefine r.target k fields
        (r.call body h r.fn r.handler r.target k fields) := by
  have method : r.dispatch.lookup h r.handler .define = (.normal (some r.fn),h) := by
    unfold Ready at ready
    change r.select h r.handler .define = _
    rw [Route.select,ite_eq_left ready]
  rw [Integrity.Proxy.define]
  exact Proxies.trapped_after_lookup (r.live h) (Route.ordinary different h) method

theorem unavailable (different : r.target ≠ r.receiver) (bad : ¬ Ready r h)
    (body : Option Log) (k : Key) (fields : Fields) :
    Integrity.Proxy.define (r.hooks body) h r.receiver k fields = some (.typeError,h) := by
  unfold Ready at bad
  rw [Integrity.Proxy.define,Proxies.dispatch]
  dsimp only [Route.hooks]
  rw [r.live h]
  dsimp only
  rw [Route.ordinary different h]
  dsimp only [Route.dispatch]
  rw [Route.select,ite_eq_right bad]
  rfl

theorem receiver_read (different : r.target ≠ r.receiver)
    (absent : ObjectBox.read h r.handler (key "get") = some .undef) (k : Key) :
    Proxies.get r.dispatch plain.calls h r.receiver k (.object r.receiver) =
      get plain.calls h r.target k (.object r.receiver) h.nodes.length := by
  have method : r.dispatch.lookup h r.handler .read = (.normal none,h) := by
    change r.select h r.handler .read = _
    rw [Route.select,ite_eq_left absent]
  rw [Proxies.get]
  exact Proxies.forwarded (r.live h) (Route.ordinary different h) method

theorem invoked (r : Route) (body : Option Log) (h : World) (k : Key) (v : V) :
    let pair := attributes h (.full (.fresh v))
    r.call body h r.fn r.handler r.target k (.full (.fresh v)) =
      (invoke body pair.2 ⟨r.target,k,pair.1⟩ (.full (.fresh v))).getD (.typeError,pair.2) := by
  intro pair
  rw [Route.call,ite_eq_left ⟨rfl,rfl,rfl⟩]
end JsProof.Test262.ClassFieldTrap
