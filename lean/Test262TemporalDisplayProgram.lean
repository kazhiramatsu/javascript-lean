import Test262TemporalDisplayCall

/-!
All programs run from any realm with the required intrinsic slots.
The concrete realm gives a nonvacuous execution and distinguishes a
fresh plain object from its zoned receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplay
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm)
open TemporalRound (Point)
open GeneratorMeta (key V ascii)
open Rounding (Civil)
open Projection (Scalar)
open Objects.Temporal.Epoch (wall Local)

structure Program where
  input : Source
  request : Request
  deriving Lean.ToExpr

def check (helpers : Bool) (p : Program) : Bool :=
  decide (p.request.helpers = helpers) &&
    (view p.input).any fun v => allows p.input v p.request

structure Execute (strict : Bool) (r : Realm) (ids : Methods) (p : Program)
    (w z : World S) : Prop where
  lookup : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.input.input.family.name)
  prototype : IntrinsicOwn.Reads w.heap r.ctor (key "prototype") (.object (r.prototype p.input.input.family))
  result : ∃ i v t, Resolved p.input v ∧ TemporalRound.Created r w v.point i t ∧
    Answered r ids p.input v t i p.request z ∧ TemporalRound.Held r z v.point i

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  harness : p.request.helpers = helpers
  runs : ∀ {S : Type} {r : Realm} {ids : Methods} {w : World S}, Available r ids p.input w →
    ∃ z, Execute strict r ids p w z ∧ w.extendsHeap z

variable {helpers strict : Bool} {p : Program}

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  obtain ⟨use,h⟩ := Bool.and_eq_true_iff.mp ok
  cases get : view p.input with
  | none => rw [get] at h; cases h
  | some v =>
    rw [get,Option.any_some] at h
    have cv := resolved get
    refine ⟨of_decide_eq_true use,?_⟩
    intro S r ids w av
    obtain ⟨i,t,made,held,wt⟩ := TemporalRound.create r w cv.converted.valid
    obtain ⟨_,run,tz⟩ := answer (av.later wt) held get h
    exact ⟨_,⟨TemporalBuiltin.resolved _ (.ctor av.first),IntrinsicOwn.HasSlot.read av.second,
      _,_,_,cv,made,run,held.more tz⟩,World.append wt tz⟩

theorem realized (valid : Verified helpers strict p) :
    ∃ z, Execute strict Example.realm Example.ids p (Example.world p.input) z ∧
      (Example.world p.input).extendsHeap z := valid.runs (Example.live _)

end JsProof.Test262.TemporalDisplay
