import Test262TemporalDisplayPluralDictionary

/-!
Run the callback on the singular name, look up the corresponding plural property in the resulting heap and run the callback again. Both primitive strings reach SameValue, and the two option objects are distinct.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayPlural
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open Resolution (singular plural names)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool}

structure Context (r : Realm) (fn : ObjectId) (v : Payload) (i m : ObjectId) (w : World S) : Prop where
  live : Live r (site v.family) w
  clean : Pristine r fn w
  saved : Saved r w v i
  dictionary : Holds r w m

theorem Context.keep (c : Context r fn v i m w) (ext : w.extendsHeap t) : Context r fn v i m t :=
  ⟨c.live.preserved ext,c.clean.more ext,c.saved.keep ext,c.dictionary.keep ext⟩

def Pair (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i m : ObjectId)
    (x : Text) (w z : World S) :=
  ∃ u s t j k, x = singular u ∧
    Bound strict "smallestUnit" (str x) ∧
    Observed strict r fn v i w (query "singularValue" x s) j t ∧
    IntrinsicOwn.Reads t.heap m (.string x) (str (plural u)) ∧
    Bound strict "smallestUnit" (str (plural u)) ∧
    Observed strict r fn v i t (query "pluralValue" (plural u) s) k z ∧
    j ≠ k ∧ Identity.same (str s) (str s) = true

theorem pair (strict : Bool) (ctx : Context r fn v i m w) (ok : valid v x = true) :
    ∃ z, Pair strict r fn v i m x w z ∧ w.extendsHeap z := by
  obtain ⟨u,s,rfl,_,_,sing,plur⟩ := compared ok
  obtain ⟨j,t,left,wt⟩ := TemporalStringPrecision.call strict ctx.live ctx.clean ctx.saved sing
  have later := ctx.keep wt
  obtain ⟨k,z,right,tz⟩ := TemporalStringPrecision.call strict later.live later.clean later.saved plur
  have fresh : j ≠ k := by
    let obj := (option (singular u)).object r fn
    have node : t.heap.node j = some obj := by
      rw [left.position,left.argument]
      exact (World.push_state w obj none).2.1
    intro eq
    rw [eq,right.absent] at node
    cases node
  exact ⟨_,⟨u,s,_,_,_,rfl,bound _ _ _,left,later.dictionary.read u,bound _ _ _,right,
    fresh,(Identity.same_iff _ _).mpr rfl⟩,World.append wt tz⟩

end JsProof.Test262.TemporalDisplayPlural
