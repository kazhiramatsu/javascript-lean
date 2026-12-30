import Test262TemporalDisplayUnitsTable
import Test262TemporalInvalidInvoke

/-!
Each invalid unit triggers its own call with a fresh shorthand object. Witness the read prefix through the first failing step, then construct and catch the RangeError without changing the receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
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
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool} {row : Row} {table : Table} {rows : List Row} {p : Program}
variable {vs : List V} {val : V} {b : World S}

structure Failed (strict : Bool) (r : Realm) (v : Payload) (i : ObjectId) (x : Text)
    (w t : World S) : Prop where
  bound : Bound strict "smallestUnit" (str x)
  method : TemporalInvalid.MemberLookup r (site v.family) w i
  callable : r.calls r.fn = true
  call : ∃ j h, w.heap.node j = none ∧ h = w.push (request.bag r x) none ∧
    j = w.heap.nodes.length ∧ TemporalInvalid.Enters (site v.family) h i [.object j] ∧
    (∃ plan err, Options.readOrder .display v.family = some plan ∧
      Options.First .display (request.lookup x) plan err ∧
      TemporalOptions.ReadTo h j .display (request.lookup x) plan err
        (Options.untilError .display (request.lookup x) plan)) ∧ TemporalInvalid.Caught r h t
  stable : Saved r t v i

theorem failure (strict : Bool) (ctx : Context r fn v i w) (ok : rejects v.family x = true) :
    ∃ t, Failed strict r v i x w t ∧ w.extendsHeap t := by
  obtain ⟨plan,err,order,bad⟩ := firstError ok
  obtain ⟨fresh,_,_,visible,ext⟩ := TemporalOptions.created ctx.clean.root request x
  have current := ctx.keep ext
  obtain ⟨t,caught,ht⟩ := TemporalInvalid.caught current.live
  exact ⟨t,⟨bound _ _ _,ctx.saved.ready.method ctx.live rfl,ctx.live.callable,
    ⟨_,_,fresh,rfl,rfl,TemporalInvalid.enters current.saved.ready _,
      ⟨plan,err,order,bad,TemporalOptions.readTo visible bad⟩,caught⟩,current.saved.keep ht⟩,
    World.append ext ht⟩

inductive Rejects (strict : Bool) (r : Realm) (v : Payload) (i a n : ObjectId) :
    Nat → List Text → World S → World S → Prop where
  | done {w : World S} : Rejects strict r v i a n n [] w w
  | next {w t z : World S} {k : Nat} {x : Text} {xs : List Text} :
      k < n → Reads w.heap a (indexKey k) (str x) → Failed strict r v i x w t →
      Rejects strict r v i a n (k+1) xs t z → Rejects strict r v i a n k (x::xs) w z

theorem rejected (strict : Bool) (ctx : Context r fn v i w)
    (data : Available w a n off (xs.map str)) (ok : xs.all (rejects v.family) = true) :
    ∃ t, Rejects strict r v i a n off xs w t ∧ w.extendsHeap t := by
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
    obtain ⟨t,seen,wt⟩ := failure strict ctx ok.1
    obtain ⟨z,tail,tz⟩ := ih (ctx.keep wt) (data.next wt) ok.2
    exact ⟨_,.next lt (get 0 _ rfl) seen tail,World.append wt tz⟩

end JsProof.Test262.TemporalDisplayUnits
