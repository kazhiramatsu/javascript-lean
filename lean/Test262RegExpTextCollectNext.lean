import Test262RegExpTextClone
import Test262RegExpTextCollectRealm

/-! Array.from captures next once. In the global-only fragment a
yield returns to active. A completed request returns done and the
array consumer stops without another pull. The phase transition is
derived from the same result used to create each iterator record. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpTextClone (Active Linked)
open RegExpIterator (nextId)
open RegExpActions (value)
open Assignment.Closing (Hooks)

def next (a : Active) (h : World) : Option (ObjectId × World) := do
  let (.normal item,t) ← RegExpExec.request a.clone.ops.exec a.iter.request h .active | none
  return IteratorResult.create t 0 (value item) item.isNone

def Next (a : Active) (h : World) (i : ObjectId) (t : World) :=
  ∃ item u, RegExpExec.Requested a.clone.ops.exec a.iter.request h .active (.normal item,u) ∧
    IteratorResult.Created u 0 (value item) item.isNone i t ∧
    RegExpExec.continuation a.iter.request (.normal item) =
      (if item.isNone then .completed else .active)

theorem resumed (link : Linked a) (ok : next a h = some (i,t)) : Next a h i t := by
  obtain ⟨⟨status,u⟩,request,last⟩ := Assign.bind_some_iff.mp ok
  cases status with
  | normal item =>
    cases last
    refine ⟨item,u,RegExpExec.request_iff.mp request,IteratorResult.created _ _ _ _,?_⟩
    cases item with
    | none => rfl
    | some => rw [RegExpExec.continuation,ite_eq_left link.global];rfl
  | _ => cases last

theorem paired (link : Linked a) (u : a.iter.source.unitAt k = some first)
    (v : a.iter.source.unitAt (k+1) = some second) (yes : Text.SurrogatePair first second) :
    RegExpExec.advance a.iter.source k a.iter.request.unicode =
      (if a.clone.full then k+2 else k+1) := by
  rw [link.advance]
  cases a.clone.full with
  | false => rfl
  | true => exact (RegExpExec.pair u v yes).1

/-- The total Hook interface has no unsupported return channel.
Only normal results can prove a successful Array.from. The rejection
branch does not certify a JavaScript exception. -/
def call (a : Active) : Calls State := fun fn self args h =>
  if self = .object a.iter.id ∧ args = [] then
    if fn = identityId then (.normal self,h)
    else if fn = nextId then
      match next a h with
      | some (i,t) => (.normal (.object i),t)
      | none => (.typeError,h)
    else (.typeError,h)
  else (.typeError,h)

def hooks (a : Active) : Hooks State :=
  ⟨call a,fun _ fn => decide (fn = identityId ∨ fn = nextId)⟩

theorem returned (link : Linked a) (ok : call a fn self args h = (.normal v,t)) :
    self = .object a.iter.id ∧ args = [] ∧
      ((fn = identityId ∧ v = self ∧ h = t) ∨ (fn = nextId ∧ ∃ i, v = .object i ∧ Next a h i t)) := by
  unfold call at ok
  split at ok
  next yes =>
    refine ⟨yes.1,yes.2,?_⟩
    split at ok
    next same => cases ok;exact .inl ⟨same,rfl,rfl⟩
    next =>
      split at ok
      next same =>
        split at ok
        next i u hit => cases ok;exact .inr ⟨same,i,rfl,resumed link hit⟩
        next => cases ok
      next => cases ok
  next => cases ok

end JsProof.Test262.RegExpTextCollect
