import Test262Assert
import Test262TemporalDisplayRoundPlan

/-!
Allocate a fresh options object per call, preserving the receiver and
its brand. Only a computed boundary violation permits a range exception.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}

def Complete (r : Realm) (expected : Option Text) (w t : World S) :=
  match expected with
  | some s => t = w ∧ Harness.Returns (some true) (.text s) (.text s)
  | none => Caught r w t

structure Invocation (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (q : Call) (w z : World S) : Prop where
  method : TemporalInvalid.MemberLookup r (site v.family) w i
  callable : r.calls r.fn = true
  call : ∃ j t, w.heap.node j = none ∧ j = w.heap.nodes.length ∧
    t = w.push (q.bag.object r fn) none ∧
    TemporalInvalid.Enters (site v.family) t i [.object j] ∧
    Resolved t j v q ∧ Complete r q.expected t z
  intact : Saved r z v i

theorem invoke {q : Call} (ctx : Context r fn v i w) (ok : q.check v = true) :
    ∃ z, Invocation r fn v i q w z ∧ w.extendsHeap z := by
  obtain ⟨fresh,node,_,ext⟩ := World.push_state w (q.bag.object r fn) none
  have next := ctx.keep ext
  have evidence := resolved (TemporalPrecision.visible next.clean (b := q.bag) node) ok
  have done : ∃ z, Complete r q.expected (w.push (q.bag.object r fn) none) z ∧
      (w.push (q.bag.object r fn) none).extendsHeap z := by
    cases q.expected with
    | none => exact TemporalInvalid.caught next.live
    | some s =>
      refine ⟨_,⟨rfl,?_⟩,World.unchanged _⟩
      exact .sameValue ((Harness.same_iff _ _).mpr rfl)
  obtain ⟨z,result,further⟩ := done
  exact ⟨z,⟨ctx.saved.ready.method ctx.live rfl,ctx.live.callable,
    ⟨_,_,fresh,rfl,rfl,TemporalInvalid.enters next.saved.ready _,evidence,result⟩,
    next.saved.keep further⟩,World.append ext further⟩

end JsProof.Test262.TemporalDisplayRound
