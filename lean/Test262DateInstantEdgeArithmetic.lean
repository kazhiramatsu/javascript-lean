import Test262DateInstantEdgeAccess

/-! AddDurationToInstant copies an already branded Duration. Subtract
also creates a duration of opposite sign. A RangeError from AddInstant
happens after those allocations, before allocating a result Instant. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096
open InstantShift (duration displacement Steps)

def shiftName : Bool → String | true => "subtract" | false => "add"

def shiftFn : Bool → ObjectId | true => 18 | false => 17

inductive Prepared (s : Store) (a : Int) : Bool → Store → Prop where
  | add : Created s (.duration (duration a)) i t → Prepared s a false t
  | sub : Created s (.duration (duration a)) i m → Created m (.duration (duration (-a))) j t →
      Prepared s a true t

inductive Finished (s : Store) : InstantShift.Completion → Store → Prop where
  | epoch : Created s (.instant ns) i t → Epoch t.time .instant i ns →
      Finished s (.instant ns) t
  | overflow : TemporalInvalid.Caught family s.time t.time → Finished s .rangeError t

structure Shifted (s : Store) (i j : ObjectId) (n : Int) (sub : Bool) (a : Int)
    (out : InstantShift.Completion) (t : Store) : Prop where
  receiver : Holds s i (.instant n)
  method : Method s i (shiftName sub) (shiftFn sub)
  operand : Holds s j (.duration (duration a))
  executed : ∃ m, Prepared s a sub m ∧ Steps n sub a out ∧ Finished m out t
  preserves : Extends s t

variable {s t : Store} {i j : ObjectId} {n a : Int} {sub : Bool}
  {out : InstantShift.Completion}

theorem shiftMethod (live : Active s) (h : Holds s i (.instant n)) (sub : Bool) :
    Method s i (shiftName sub) (shiftFn sub) := by
  cases sub <;>
    exact ⟨rfl,live.methods _ (.inl (by decide)),fun _ =>
      ⟨_,Search.parent h.node rfl rfl (.own live.prototype rfl),.data⟩⟩

theorem prepare (h : Holds s j (.duration (duration a)))
    (valid : (duration (displacement sub a)).valid = true) :
    ∃ m, Prepared s a sub m ∧ Extends s m := by
  obtain ⟨i,m,fresh⟩ := allocate s h.valid
  cases sub with
  | false => exact ⟨m,.add fresh,fresh.preserves⟩
  | true =>
    obtain ⟨k,t,copy⟩ := allocate m (x:=.duration (duration (-a))) valid
    exact ⟨t,.sub fresh copy,fresh.preserves.trans copy.preserves⟩

theorem finishShift (live : Active s) (ok : Steps n sub a out) :
    ∃ t, Finished s out t ∧ Extends s t := by
  cases ok with
  | success _ valid =>
    obtain ⟨i,t,made⟩ := allocate s (x:=.instant _) valid
    exact ⟨t,.epoch made (read (live.keep made.preserves) made.holds),made.preserves⟩
  | overflow _ _ =>
    obtain ⟨t,caught,pres⟩ := rangeError live
    exact ⟨t,.overflow caught,pres⟩

theorem shifted (live : Active s) (h : Holds s i (.instant n))
    (operand : Holds s j (.duration (duration a)))
    (valid : (duration (displacement sub a)).valid = true)
    (result : InstantShift.run n sub a = out) :
    ∃ t, Shifted s i j n sub a out t := by
  obtain ⟨m,ready,ext⟩ := prepare operand valid
  have step := InstantShift.run_iff.mp result
  obtain ⟨t,endStep,post⟩ := finishShift (live.keep ext) step
  exact ⟨t,h,shiftMethod live h sub,operand,⟨m,ready,step,endStep⟩,ext.trans post⟩

end JsProof.Test262.DateInstantEdge
