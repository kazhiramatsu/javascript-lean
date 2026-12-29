import Test262IteratorRelayPrototype

/-! A bound arrow ignores this. In the second handler form the
target's identity method gets the handler proxy as this from apply.
Its result becomes the target of a new proxy. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response data root stuck allocate)
open Iteration.Helper (Request)
open Iteration.From (Handle)
open IteratorPlan (iterCtor iterProto staticRead static_get)
open IteratorShape (fromId)
open IteratorFrom (cfg)
open Iteration.ProxyFrom (run request Wrapped)

def arrow (s : State) : BoundForward.Call Cell := fun h fn _self args => do
  guard args.isEmpty
  if fn = s.next then
    return allocate h (IteratorFrom.result ⟨false,.number (.ofNat s.initial)⟩)
  guard (decide (s.leave = some fn))
  return allocate h (IteratorFrom.result ⟨true,.undef⟩)

def applyIdentity (s : State) (h : Memory) (b : BoundForward.Binding) (args : List V) :
    Option Response := do
  guard (decide (s.identity = some b.target) && decide (b.receiver = .object s.graph.relay.outer))
  let (.normal (.object list),t) := IteratorTrace.array h (args.map some) | none
  let [] ← IteratorStream.readArray t list | none
  let (id,u) := newProxy t s.graph.relay
  return (.normal (.object id),u)

theorem applied {s h b args id u}
    (ok : applyIdentity s h b args = some (.normal (.object id),u)) :
    s.identity = some b.target ∧ b.receiver = .object s.graph.relay.outer ∧
    ∃ list t, IteratorTrace.array h (args.map some) = (.normal (.object list),t) ∧
      IteratorStream.readArray t list = some [] ∧ t.node id = none ∧
      innerTarget u id = some s.graph.relay.outer := by
  obtain ⟨_,check,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fn,receiver⟩ := Bool.and_eq_true_iff.mp (guarded check)
  split at rest
  next eq =>
    obtain ⟨vs,read,tail⟩ := Assign.bind_some_iff.mp rest
    cases vs with
    | nil =>
      cases tail
      exact ⟨of_decide_eq_true fn,of_decide_eq_true receiver,_,_,eq,read,inner_proxy ..⟩
    | cons => cases tail
  · cases rest

def invoke (s : State) (id : ObjectId) (self : V) (args : List V) (h : Memory) :
    Option Response := do
  let b ← binding h id
  match s.mode with
  | .bind _ => b.invoke (arrow s) h self args
  | .relay => applyIdentity s h b args

theorem bound_ignores {s : State} {hasReturn : Bool} (bound : s.mode = .bind hasReturn)
    (id : ObjectId) (left right : V) (vs : List V) (h : Memory) :
    invoke s id left vs h = invoke s id right vs h := by
  unfold invoke
  rw [bound]
  rfl

def ops (s : State) : Assignment.Closing.Hooks Cell :=
  ⟨fun id self args h => (invoke s id self args h).getD (stuck h),
   fun h id => (binding h id).isSome⟩

def convert (s : State) (h : Memory) : Option (Handle × Memory) := do
  guard (decide (staticRead h iterCtor (key "from") = some (.object fromId)))
  guard (decide (staticRead h iterCtor (key "prototype") = some (.object iterProto)))
  let (.normal w,t) ← run (access s) (ops s) cfg h s.graph.proxy | none
  guard (w.slot.isSome && !(data t).invalid)
  return (w,t)

def Converted (s : State) (h : Memory) (w : Handle) (t : Memory) :=
  Get (ops s).call h iterCtor (key "from") (.object iterCtor) h.nodes.length
    (.normal (.object fromId),h) ∧
  Get (ops s).call h iterCtor (key "prototype") (.object iterCtor) h.nodes.length
    (.normal (.object iterProto),h) ∧ w.slot.isSome = true ∧ (data t).invalid = false ∧
    Wrapped (access s) (ops s) cfg h s.graph.proxy w t

theorem converted {s h w t} (ok : convert s h = some (w,t)) : Converted s h w t := by
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,second,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨tag,z⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal handle =>
    obtain ⟨_,check,eq⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨brand,valid⟩ := Bool.and_eq_true_iff.mp (guarded check)
    rw [Bool.not_eq_true'] at valid
    cases eq
    exact ⟨static_get (of_decide_eq_true (guarded first)) _,
      static_get (of_decide_eq_true (guarded second)) _,brand,valid,
      (Iteration.ProxyFrom.wrap_iff brand).mp ran⟩
  | _ => cases rest

def perform (s : State) (h : Memory) (w : Handle) (q : Request) : Option Memory := do
  guard (decide (staticRead h w.id (IteratorFrom.property q) = some (.object (IteratorFrom.fn q))))
  let (.normal _,t) ← request (access s) (ops s) root h (IteratorFrom.slot w (.object w.id)) q
    | none
  guard (!(data t).invalid)
  return t

def Performed (s : State) (h : Memory) (w : Handle) (q : Request) (t : Memory) :=
  Get (ops s).call h w.id (IteratorFrom.property q) (.object w.id) h.nodes.length
    (.normal (.object (IteratorFrom.fn q)),h) ∧ (data t).invalid = false ∧
    ∃ v, request (access s) (ops s) root h w.slot q = some (.normal v,t)

theorem performed {s h w q t} (ok : perform s h w q = some t) : Performed s h w q t := by
  obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,u⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal v =>
    obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
    rw [IteratorFrom.slot,ite_eq_left rfl] at ran
    cases eq
    exact ⟨static_get (of_decide_eq_true (guarded found)) _,IteratorTrace.false_of_guard valid,v,ran⟩
  | _ => cases rest

end JsProof.Test262.IteratorRelay
