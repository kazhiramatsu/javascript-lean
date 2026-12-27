import Test262ProxyCall

/-!
Receiver propagation, fresh argument-list and descriptor allocations,
post-trap validation and the value of the source assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
theorem for_child {s : StoreState} {i k o}
    (child : i ≠ s.proxy) (slot : s.data i = some o) (parent : o.prototype = some s.proxy) :
    reaches s i k = true ↔ o.own k = none := by
  have diff : (i == s.proxy) ≠ true := fun h => child (Nat.eq_of_beq_eq_true h)
  rw [reaches,ite_eq_right diff,slot]
  change ((o.own k).isNone && o.prototype == some s.proxy) = true ↔ _
  rw [parent]
  have reflexive : (some s.proxy == some s.proxy) = true := Nat.beq_refl _
  rw [reflexive]
  cases o.own k <;> constructor <;> intro ok <;> first | rfl | cases ok

theorem forwarded_receiver {s : StoreState} {x i k o}
    (binding : s.idOf x = some i) (child : i ≠ s.proxy) (slot : s.data i = some o)
    (parent : o.prototype = some s.proxy) (hole : o.own k = none) :
    s.receiver x k = some i := by
  rw [StoreState.receiver]
  refine repack binding ?_
  rw [(for_child child slot parent).mpr hole]; rfl

theorem blocked_receiver {s : StoreState} {x i k o d}
    (binding : s.idOf x = some i) (child : i ≠ s.proxy) (slot : s.data i = some o)
    (parent : o.prototype = some s.proxy) (present : o.own k = some d) :
    s.receiver x k = none := by
  have hit : reaches s i k = false := by
    cases answer : reaches s i k with
    | false => rfl
    | true =>
      have missing := (for_child child slot parent).mp answer
      rw [present] at missing
      cases missing
  rw [StoreState.receiver,binding]
  change (guard (reaches s i k) >>= fun _ => some i) = none
  rw [hit]; rfl

theorem inherited_write {s : StoreState} {x i k o} {link : Link} {a : Term} {v}
    (binding : s.idOf x = some i) (child : i ≠ s.proxy) (slot : s.data i = some o)
    (parent : o.prototype = some s.proxy) (hole : o.own k = none)
    (prop : link.resolve s = some k) (rhs : (topLevel s).evaluate a = some v) :
    route s (.write x link a) = some (.write k v i) := by
  rw [route]
  refine repack prop ?_
  refine repack rhs ?_
  exact repack (forwarded_receiver binding child slot parent hole) rfl

theorem Invoked.trace {w op value events final}
    (ran : Invoked w op (value,events,final)) :
    events.head? = some (op.called w.store) ∧ op.method = w.active.method := by
  cases ran with
  | proxy supported _ _ _ _ =>
    unfold supports at supported
    rw [Bool.and_eq_true] at supported
    exact ⟨rfl,of_decide_eq_true supported.1⟩

theorem Dispatched.inherited_write {w : World} {x i k o} {link : Link} {a : Term} {v z es t}
    (binding : w.store.idOf x = some i) (child : i ≠ w.store.proxy)
    (slot : w.store.data i = some o) (parent : o.prototype = some w.store.proxy)
    (hole : o.own k = none) (prop : link.resolve w.store = some k)
    (rhs : (topLevel w.store).evaluate a = some v)
    (ran : Dispatched w (.write x link a) (z,es,t)) :
    es.head? = some (.call .set (.object w.store.handler)
      [.object w.store.target,fromKey k,v,.object i]) := by
  cases ran with
  | link path _ _ => cases path
  | trap _ hit ok =>
    rw [ProxyCall.inherited_write binding child slot parent hole prop rhs] at hit
    cases hit
    exact ok.trace.1

theorem descriptor_fresh (s : StoreState) (k : Key) (d : Properties.Fields) :
    let t := ((Operation.define k d).tail s).2
    s.heap.node s.heap.nodes.length = none ∧
    t.heap.node s.heap.nodes.length = some (descriptorObject d) :=
  ⟨s.heap.allocate_fresh (descriptorObject d),s.heap.node_allocate (descriptorObject d)⟩

theorem descriptor_ne_input {s : StoreState} {i obj}
    (input : s.heap.node i = some obj) : s.heap.nodes.length ≠ i := by
  intro eq
  subst i
  have missing : s.heap.node s.heap.nodes.length = none := s.heap.allocate_fresh {}
  rw [input] at missing
  cases missing

theorem argument_array_fresh (s : StoreState) (ctx : V) (args : List V) :
    let t := ((Operation.apply ctx args).tail s).2
    s.heap.node s.heap.nodes.length = none ∧
    t.heap.node s.heap.nodes.length = some (arrayObject args.length args) :=
  ⟨s.heap.allocate_fresh (arrayObject args.length args),
    s.heap.node_allocate (arrayObject args.length args)⟩

theorem assignment {s : StoreState} {k v i claim obj}
    (target : s.ordinary s.target = some obj) (truth : Properties.truthy claim = true)
    (valid : Proxies.honorsWrite v (obj.own k) = true) :
    finish s (.write k v i) (.value claim) = some (v,s) := by
  change ordinaryReply s (.write k v i) claim = _
  rw [ordinaryReply]
  refine repack target ?_
  change (guard (Properties.truthy claim && Proxies.honorsWrite v (obj.own k)) >>= fun _ => some (v,s)) = _
  rw [truth,valid]; rfl

theorem assignment_requires {s : StoreState} {k v i claim z t}
    (done : finish s (.write k v i) (.value claim) = some (z,t)) :
    z = v ∧ t = s ∧ Properties.truthy claim = true ∧
    ∃ obj, s.ordinary s.target = some obj ∧ Proxies.honorsWrite v (obj.own k) = true := by
  change ordinaryReply s (.write k v i) claim = _ at done
  rw [ordinaryReply] at done
  obtain ⟨obj,target,done⟩ := unpack done
  obtain ⟨_,checked,done⟩ := unpack done
  cases done
  have ok := guarded checked
  rw [Bool.and_eq_true] at ok
  exact ⟨rfl,rfl,ok.1,obj,target,ok.2⟩
end JsProof.Test262.ProxyCall
