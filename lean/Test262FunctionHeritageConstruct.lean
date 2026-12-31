import Test262FunctionHeritageBind
import ObjectArrayCreate

/-! Constructing the child with one fresh array argument. The normal result is the new receiver. The body stores the supplied reference as an own data property and falls through. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionHeritage
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)

open FunctionNew.Base (construct Constructed construct_iff)

def setData (arg : ObjectId) : FunctionNew.Base.Body Unit := fun j h => do
  let t ← put h j (key "data") arg
  return (.normal .undef,t)

theorem stores {h j arg out} (step : setData arg j h = some out) :
    ∃ t, Written h j (key "data") arg t ∧ out = (.normal .undef,t) := by
  unfold setData at step
  obtain ⟨t,a,r⟩ := unpack step
  exact ⟨t,written a,(Option.some.inj r).symm⟩

def build (h : Store) : Option (ObjectId × Store) := do
  let f ← locate h .child
  guard (decide (f = subFn))
  let arr ← Arrays.literal (some arrayProto) []
  let (arg,g) := h.allocate arr
  let (.normal (.object j),t) ← construct FunctionSurface.call (setData arg) root f 4 g | none
  guard (decide (project t j (key "data") = some arg))
  return (j,t)

def Built (h : Store) (j : ObjectId) (t : Store) :=
  Located h .child subFn ∧ ∃ arr arg g,
    Arrays.literal (some arrayProto) [] = some arr ∧ h.allocate arr = (arg,g) ∧
    Constructed FunctionSurface.call (setData arg) root subFn 4 g (.normal (.object j),t) ∧
    Picked t j (key "data") arg

theorem built {h j t} (ok : build h = some (j,t)) : Built h j t := by
  unfold build at ok
  obtain ⟨f,a,r⟩ := unpack ok
  obtain ⟨_,b,r⟩ := unpack r
  have eq : f = subFn := of_decide_eq_true (GeneratorMeta.guarded b)
  subst f
  obtain ⟨arr,c,r⟩ := unpack r
  cases hr : h.allocate arr with
  | mk arg g =>
    rw [hr] at r
    obtain ⟨⟨reply,s⟩,d,r⟩ := unpack r
    cases reply with
    | normal val =>
      cases val with
      | object i =>
        obtain ⟨_,e,r⟩ := unpack r
        cases r
        exact ⟨located a,arr,arg,g,c,hr,construct_iff.mp d,
          picked (of_decide_eq_true (GeneratorMeta.guarded e))⟩
      | _ => cases r
    | _ => cases r

end JsProof.Test262.FunctionHeritage
