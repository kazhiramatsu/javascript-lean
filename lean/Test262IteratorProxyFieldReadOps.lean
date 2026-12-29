import ObjectDescriptorDynamic
import ObjectProxyHas
import Test262IteratorProxyMap
import Test262IteratorProxyCounterSet

/-! A descriptor object can itself be returned through a proxy.
The has and get traps run Reflect first, then append to the shared
observer. Conversion sees the heap produced by each operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyField
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root stuck)
open IteratorTrap (Graph capture Captured actual emit emitted Emitted)
open IteratorInputs (hooks)
open IteratorProxyMap (fetched fetched_ok Fetched)
open Proxies

def hasTrap (g : Graph) (h : Memory) (fn : ObjectId) (self : V) (args : List V) :
    Option Response := do
  let [.object i,.primitive (.text k)] := args | none
  guard (decide (fn+1 = h.nodes.length ∧ self = .object g.relay.outer ∧ i = g.target))
  let (.normal yes,t) ← Presence.direct h i (.string k) | none
  return (.normal (.primitive (.flag yes)),← emit t g.relay.log "has" args)

def hasOps (g : Graph) : Presence.Hooks Cell where
  link := IteratorTrap.route g
  method h owner := do
    let (id,t) ← capture g.relay h owner (key "has")
    return (.normal (some id),t)
  call := hasTrap g

theorem hasTrap_order {g h fn self args z} (ok : hasTrap g h fn self args = some z) :
    fn+1 = h.nodes.length ∧ self = .object g.relay.outer ∧ ∃ k yes t u,
      args = [.object g.target,.primitive (.text k)] ∧
      Presence.direct h g.target (.string k) = some (.normal yes,t) ∧
      Emitted t g.relay.log "has" args u ∧ z = (.normal (.primitive (.flag yes)),u) := by
  unfold hasTrap at ok
  split at ok
  next _ target k =>
    obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,got,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨fresh,handler,same⟩ := of_decide_eq_true (guarded test)
    split at rest
    next eq =>
      obtain ⟨u,log,done⟩ := Assign.bind_some_iff.mp rest
      cases eq
      subst target
      exact ⟨fresh,handler,k,_,_,u,rfl,got,emitted log,(Option.some.inj done).symm⟩
    · cases rest
  · cases ok

def primitiveRead (g : Graph) (h : Memory) (fn owner target : ObjectId)
    (k : Key) (receiver : V) : Option Response := do
  let (.normal (.primitive x),t) ← fetched g h fn owner target k receiver | none
  return (.normal (.primitive x),t)

def readOps (g : Graph) : Proxies.Hooks Cell :=
  { IteratorTrap.proxy g with read := fun h fn owner target k receiver =>
      (primitiveRead g h fn owner target k receiver).getD (stuck h) }

theorem primitive_read {g h fn owner target k receiver out}
    (ok : primitiveRead g h fn owner target k receiver = some out) :
    ∃ x t, Fetched g h fn owner target k receiver (.primitive x) t ∧
      out = (.normal (.primitive x),t) := by
  obtain ⟨reply,got,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    exact ⟨_,_,fetched_ok got,(Option.some.inj rest).symm⟩
  · cases rest

def dynamic (g : Graph) : Properties.Dynamic.Ops Cell where
  base := ⟨hooks.call,hooks.callable⟩
  has := Presence.run (hasOps g)
  get h i k := Proxies.get (readOps g) hooks.call h i k (.object i)

theorem presence {g h i k out} (ok : (dynamic g).has h i k = some out) :
    Presence.Executed (hasOps g) h i k out := Presence.run_iff.mp ok

end JsProof.Test262.IteratorProxyField
