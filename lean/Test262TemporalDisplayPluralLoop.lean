import Test262TemporalDisplayPluralCall

/-!
Iterate the dense array using its initial length. Each indexed read takes place after both calls of the previous iteration. Allocations retain the remaining entries.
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

inductive Loop (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i m : ObjectId) (a n : Nat) : Nat → List Text → World S → World S → Prop where
  | done {h : World S} : Loop strict r fn v i m a n n [] h h
  | next {off : Nat} {name : Text} {ys : List Text} {h b u : World S} :
      off < n → IntrinsicOwn.Reads h.heap a (Assign.indexKey off) (str name) →
      Pair strict r fn v i m name h b →
      Loop strict r fn v i m a n (off+1) ys b u →
      Loop strict r fn v i m a n off (name::ys) h u

theorem loop (strict : Bool) (ctx : Context r fn v i m w)
    (data : TemporalTypes.Available w a n off (xs.map str)) (ok : xs.all (valid v) = true) :
    ∃ z, Loop strict r fn v i m a n off xs w z ∧ w.extendsHeap z := by
  induction xs generalizing w off with
  | nil =>
    have eq : off = n := data.1
    rw [eq]
    exact ⟨_,.done,World.unchanged _⟩
  | cons x xs ih =>
    obtain ⟨_,get⟩ := data.2 _ (World.unchanged _)
    have lt : off < n := by
      have size : off + ((xs.map str).length+1) = n := data.1
      rw [← size,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,seen,wt⟩ := pair strict ctx ok.1
    obtain ⟨z,tail,tz⟩ := ih (ctx.keep wt) (data.next wt) ok.2
    exact ⟨_,.next lt (get 0 _ rfl) seen tail,World.append wt tz⟩

end JsProof.Test262.TemporalDisplayPlural
