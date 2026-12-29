import Test262IteratorProxyFieldReadOps

/-! A full own data descriptor becomes a fresh ordinary object. The
handler may return that object directly or a proxy around it. The outer
[[GetOwnProperty]] holds a snapshot during the subsequent conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyField
open Objects Values
open GeneratorMeta (V guarded)
open IteratorTrace (Memory Cell root stuck)
open IteratorTrap (Graph actual emit Emitted emitted)
open IteratorProxyCounter (field mutable_field)
open IteratorInputs (hooks)
open Reflection.Trap (arguments descriptor)

def wrap (nested : Bool) (log i : ObjectId) (h : Memory) :
    Option (Outcome Cell Proxies.Report) := do
  if nested then
    let (p,t) := IteratorProxyMap.handler log i h
    guard (decide (p.proxy - 5 = i))
    return (.normal (.delayed p.proxy),t)
  return (.normal (.delayed i),h)

def report (nested : Bool) (g : Graph) (h : Memory) (fn handler target : ObjectId)
    (k : Key) : Option (Outcome Cell Proxies.Report) := do
  guard (decide (actual g h fn handler target (.object g.proxy)))
  let old ← field h target k
  let (i,t) := h.allocate (descriptor root (Properties.Fields.full (.fresh old)))
  let u ← emit t g.relay.log "getOwnPropertyDescriptor" (arguments root target h (.own k)).1
  wrap nested g.relay.log i u

theorem reported {nested g h fn handler target k z}
    (ok : report nested g h fn handler target k = some z) :
    actual g h fn handler target (.object g.proxy) ∧
    ∃ o old i t u, h.node target = some o ∧ o.own k = some (.fresh old) ∧
      h.allocate (descriptor root (Properties.Fields.full (.fresh old))) = (i,t) ∧
      h.node i = none ∧
      Emitted t g.relay.log "getOwnPropertyDescriptor" (arguments root target h (.own k)).1 u ∧
      wrap nested g.relay.log i u = some z := by
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,push,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,found,own⟩ := mutable_field read
  exact ⟨of_decide_eq_true (guarded valid),o,v,_,_,u,found,own,rfl,
    h.allocate_fresh (descriptor root (Properties.Fields.full (.fresh v))),emitted push,rest⟩

theorem nested_target {log i h z} (ok : wrap true log i h = some z) :
    ∃ g t, IteratorProxyMap.handler log i h = (g,t) ∧
      g = IteratorProxyMap.graph log (g.proxy-5) g.proxy ∧
      g.proxy-5 = i ∧ z = (.normal (.delayed g.proxy),t) := by
  have shape := IteratorProxyMap.handler_layout log i h
  rw [wrap] at ok
  cases created : IteratorProxyMap.handler log i h with
  | mk g t =>
    rw [created] at shape
    dsimp only [Bool.true_eq,ite_true] at ok
    rw [created] at ok
    obtain ⟨_,offset,done⟩ := Assign.bind_some_iff.mp ok
    have eq := of_decide_eq_true (guarded offset)
    exact ⟨g,t,rfl,by rw [eq]; exact shape.2.1,eq,(Option.some.inj done).symm⟩

def shape (nested : Bool) (log : ObjectId) (h : Memory) (i : ObjectId) :
    Properties.Dynamic.Ops Cell :=
  if nested then dynamic (IteratorProxyMap.graph log (i-5) i)
  else Properties.Dynamic.ordinary ⟨hooks.call,hooks.callable⟩ h.nodes.length

def complete (nested : Bool) (log : ObjectId) (h : Memory) (i : ObjectId) :
    Option (Outcome Cell Descriptor) :=
  (Properties.Dynamic.convert (shape nested log h i) i h {} Properties.order).map
    (Outcome.map Properties.Fields.complete)

theorem converted {nested log h i out} (ok : complete nested log h i = some out) :
    ∃ result, Properties.Dynamic.Converts (shape nested log h i) i h {}
      [.enumerable,.configurable,.value,.writable,.getter,.setter] result ∧
      out = result.map Properties.Fields.complete := by
  obtain ⟨v,ran,rfl⟩ := Assign.map_some ok
  exact ⟨v,Properties.Dynamic.convert_iff.mp ran,rfl⟩

def inspecting (nested : Bool) (g : Graph) : Proxies.Hooks Cell :=
  {readOps g with
    own := fun h fn handler target k =>
      (report nested g h fn handler target k).getD (.typeError,(stuck h).2)
    complete := fun h i =>
      (complete nested g.relay.log h i).getD (.typeError,(stuck h).2)}

end JsProof.Test262.IteratorProxyField
