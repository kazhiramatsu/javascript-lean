import Test262IteratorProxyMapRealm

/-! Forward Reflect.get before emitting the log entry. Its three
arguments are the target, the string key and the receiver. Filtering out
objects therefore leaves exactly the key. A retrieved method is bound to
a freshly created proxy, preserving the target and the log. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyMap
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root stuck)
open IteratorTrap (Graph actual emit emitted Emitted)
open IteratorRelay (binding closeOver)
open IteratorInputs (hooks userNext)
open IteratorClosure (userReturn)
open IteratorPlan (staticRead static_get)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

def fetched (g : Graph) (h : Memory) (fn handlerId target : ObjectId) (k : Key)
    (receiver : V) : Option Response := do
  guard (decide (actual g h fn handlerId target receiver))
  let (.normal value,t) ← Objects.get hooks.call h target k receiver h.nodes.length | none
  let args := (Reflection.Trap.arguments root target h (.read k receiver)).1
  return (.normal value,← emit t g.relay.log "get" args)

def Fetched (g : Graph) (h : Memory) (fn handlerId target : ObjectId) (k : Key)
    (receiver value : V) (out : Memory) :=
  actual g h fn handlerId target receiver ∧ ∃ args t,
    Reflection.Trap.arguments root target h (.read k receiver) = (args,h) ∧
    Get hooks.call h target k receiver h.nodes.length (.normal value,t) ∧
    Emitted t g.relay.log "get" args out

theorem fetched_ok {g h fn handlerId target k receiver x u}
    (ok : fetched g h fn handlerId target k receiver = some (.normal x,u)) :
    Fetched g h fn handlerId target k receiver x u := by
  obtain ⟨_,test,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨reply,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,log,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨of_decide_eq_true (guarded test),_,_,rfl,get_iff.mpr read,emitted log⟩
  · cases rest

def supported (k : Key) (i : ObjectId) :=
  (k = key "map" ∧ i = IteratorPlan.Method.map.id) ∨
    (k = nextKey ∧ i = userNext) ∨ (k = returnKey ∧ i = userReturn)

instance (k : Key) (i : ObjectId) : Decidable (supported k i) := by
  unfold supported; infer_instance

def bound (g : Graph) (h : Memory) (k : Key) (i : ObjectId) :
    Option (ObjectId × Memory) := do
  guard (decide (supported k i))
  guard (decide (staticRead h i (key "bind") = some (.object bindId)))
  let (fresh,t) := handler g.relay.log g.target h
  return closeOver t i fresh.proxy

def Bound (g : Graph) (h : Memory) (k : Key) (i j : ObjectId) (u : Memory) :=
  supported k i ∧
    (∀ call, Get call h i (key "bind") (.object i) h.nodes.length (.normal (.object bindId),h)) ∧
    ∃ target t, handler g.relay.log g.target h = (target,t) ∧
      h.node target.proxy = none ∧ target = graph g.relay.log g.target target.proxy ∧
      t.node j = none ∧ binding u j = some ⟨i,.object target.proxy,[]⟩

theorem bound_ok {g h k i j u} (ok : bound g h k i = some (j,u)) : Bound g h k i j u := by
  obtain ⟨_,allowed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
  have shape := handler_layout g.relay.log g.target h
  cases made : handler g.relay.log g.target h with
  | mk target t =>
    rw [made] at shape done
    cases done
    exact ⟨of_decide_eq_true (guarded allowed),static_get (of_decide_eq_true (guarded read)),
      target,t,made,shape.1,shape.2.1,IteratorRelay.captures t i target.proxy⟩

def read (g : Graph) (h : Memory) (fn handlerId target : ObjectId) (k : Key)
    (receiver : V) : Option Response := do
  let (.normal (.object method),t) ← fetched g h fn handlerId target k receiver | none
  let (j,u) ← bound g t k method
  return (.normal (.object j),u)

theorem read_ok {g h fn handlerId target k receiver j u}
    (ok : read g h fn handlerId target k receiver = some (.normal (.object j),u)) :
    ∃ i t, Fetched g h fn handlerId target k receiver (.object i) t ∧ Bound g t k i j u := by
  obtain ⟨reply,got,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    obtain ⟨⟨id,t⟩,closed,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨_,_,fetched_ok got,bound_ok closed⟩
  · cases rest

def proxy (g : Graph) : Proxies.Hooks Cell :=
  {IteratorTrap.proxy g with read := fun h fn handlerId target k receiver =>
    (read g h fn handlerId target k receiver).getD (stuck h)}

end JsProof.Test262.IteratorProxyMap
