import Test262IteratorRelayGet

/-! OrdinaryHasInstance begins at the captured iterator's prototype.
The incoming object may now be a second proxy targeting the handler.
In that case the handler's raw object has neither a getPrototypeOf
nor an isExtensible trap and both operations reach the dummy target. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay
open Objects
open GeneratorMeta (key guarded)
open IteratorTrace (Memory root)
open IteratorTrap (capture captured Captured emit emitted Emitted)

def target (s : State) (h : Memory) (i : ObjectId) : Option ObjectId :=
  if i = s.graph.proxy then some s.graph.target else innerTarget h i

def ordinary (s : State) (h : Memory) (i : ObjectId) : Option ObjectId := do
  let c := s.graph.relay
  if i = c.outer then
    guard (absent h c "getPrototypeOf" && absent h c "isExtensible")
    return c.dummy
  guard (decide (i = s.graph.target))
  return i

def probe (h : Memory) (target : ObjectId) :=
  (Reflection.Trap.arguments root target h .prototype).1

def inherits (s : State) (h : Memory) (i p : ObjectId) : Option (Bool × Memory) := do
  let c := s.graph.relay
  let id ← target s h i
  let (_,t) ← capture c h c.outer (key "getPrototypeOf")
  let u ← emit t c.log "getPrototypeOf" (probe t id)
  let base ← ordinary s u id
  let o ← u.node base
  guard o.extensible
  let b ← Prototypes.walk u p o.prototype u.nodes.length
  return (b,u)

def Followed (s : State) (h : Memory) (i p : ObjectId) (b : Bool) (u : Memory) :=
  let c := s.graph.relay
  ∃ id fn t base o, target s h i = some id ∧
    Captured c h c.outer (key "getPrototypeOf") fn t ∧
    Emitted t c.log "getPrototypeOf" (probe t id) u ∧ ordinary s u id = some base ∧
    u.node base = some o ∧ o.extensible = true ∧
    Lineage.reflectGet u (.object base) = some (.normal (Prototypes.encode o.prototype),u) ∧
    Lineage.contains u base p = some b ∧ (b = true ↔ Prototypes.leads u o.prototype p)

theorem followed {s h i p b u} (ok : inherits s h i p = some (b,u)) :
    Followed s h i p b u := by
  obtain ⟨id,resolved,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨fn,t⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,logged,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨base,effective,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,atNode,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨yes,walk,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  refine ⟨id,fn,t,base,o,resolved,captured got,emitted logged,effective,atNode,guarded valid,
    ?_,?_,Prototypes.walk_iff walk⟩
  · rw [Lineage.reflectGet,Lineage.direct,atNode]; rfl
  · rw [Lineage.contains,atNode]; exact walk

theorem nested_fallback {s h id} (ok : ordinary s h s.graph.relay.outer = some id) :
    id = s.graph.relay.dummy ∧
    (∀ n, n = "getPrototypeOf" ∨ n = "isExtensible" →
      Get IteratorInputs.hooks.call h s.graph.relay.handler (key n) (.object s.graph.relay.handler)
        h.nodes.length (.normal .undef,h)) := by
  dsimp only [ordinary] at ok
  rw [ite_eq_left rfl] at ok
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨proto,openTarget⟩ := Bool.and_eq_true_iff.mp (guarded valid)
  cases eq
  refine ⟨rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact no_trap proto
  · exact no_trap openTarget

def access (s : State) : Iteration.ProxyFrom.Access IteratorTrace.Cell := ⟨read s,inherits s⟩

end JsProof.Test262.IteratorRelay
