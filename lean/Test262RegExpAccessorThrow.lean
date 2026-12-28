import Test262RegExpAccessorInstall

/-! An own getter closes over one error constructor. Its call has
the lookup receiver as this and no arguments. The returned exception
object must be freshly allocated, with the corresponding prototype. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpAccessor
open Objects
open RegExpFlagError (Target Reply)
open StringScripts (World State proto)

def raise (h : World) : Target → Reply
  | .custom => RegExpFlagError.raise h
  | .harness => StringScripts.raiseError h

def getter (ms : Methods) : Calls State := fun id self args h =>
  match lookup ms id with
  | none => RegExpClosures.unsupported h
  | some target =>
    if self = .object receiver ∧ args = [] then raise h target
    else RegExpClosures.unsupported h

def Raised (h : World) (i : ObjectId) (u : World) : Target → Prop
  | .custom => RegExpFlagError.Constructed h i u
  | .harness => h.allocate (proto 6) = (i,u) ∧ h.node i = none ∧ u.node i = some (proto 6)

theorem raised (ok : raise h target = (.throwValue (.object i),u)) : Raised h i u target := by
  cases target with
  | custom => exact RegExpFlagError.raised ok
  | harness =>
    cases ok
    exact ⟨rfl,h.allocate_fresh (proto 6),h.node_allocate (proto 6)⟩

theorem Raised.fresh (ok : Raised h i u target) : h.node i = none := by
  cases target with
  | custom => obtain ⟨_,_,_,fresh,_⟩ := ok;exact fresh
  | harness => exact ok.2.1

def issue (ms : Methods) (h : World) (s : Site) : Option (ObjectId × World) := do
  let o ← h.node receiver
  let .accessor (some id) none false false ← o.own s.key | none
  let target ← lookup ms id
  let (.throwValue (.object i),u) := raise h target | none
  return (i,u)

structure Thrown (ms : Methods) (h : World) (s : Site) (i : ObjectId) (u : World) : Prop where
  function : ∃ o id target, h.node receiver = some o ∧
    o.own s.key = some (.accessor (some id) none false false) ∧ lookup ms id = some target ∧
    getter ms id (.object receiver) [] h = (.throwValue (.object i),u) ∧ Raised h i u target
  access : Get (getter ms) h receiver s.key (.object receiver) 3 (.throwValue (.object i),u)
  fresh : h.node i = none

theorem thrown (ok : issue ms h s = some (i,u)) : Thrown ms h s i u := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨desc,own,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next id =>
    obtain ⟨target,find,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next j t hit =>
      cases last
      have called : getter ms id (.object receiver) [] h = (.throwValue (.object i),u) := by
        rw [getter,find]
        exact hit
      have error := raised hit
      refine ⟨⟨o,id,target,node,own,find,called,error⟩,⟨_,.own node own,?_⟩,error.fresh⟩
      rw [← called]
      exact .getter
    next => cases last
  next => cases rest

end JsProof.Test262.RegExpAccessor
