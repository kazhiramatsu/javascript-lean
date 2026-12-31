import Test262TemporalDurationPeakInput

/-!
Comparison creates two different empty durations, one per expression. Re-read the original argument in second position and derive the opposite signed result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationPeak
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open TemporalDurationReject (Fields Pristine Prepared)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure label)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (operand Converted converted)
open TemporalInvalid (Realm Live MemberLookup Enters Site)
open TemporalBuiltin (ValueSlot Resolved)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k l fn : ObjectId} {r : Realm}
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool} {src : Source}

def compareValue (n : Int) : V := .primitive (.number (.ofInt n))

structure CompareCall (strict : Bool) (e : Env) (w : World S) (src : Source) (x : V)
    (d : Duration) (first : Bool) (expected : Int) (z : World S) : Prop where
  target : Resolved strict w.heap e.base.root e.base.fn Mode.compare.site.target
  callable : e.base.calls e.base.fn = true
  prepare : ∃ i t, Empty strict e w i t ∧ Two e t i src x d first z
  computation : DurationOrder.Computes (if first then d else blank)
    (if first then blank else d) (.number expected)
  result : Bound strict (if first then "result1" else "result2") (compareValue expected)
  signed : (Literal.integer expected).Exact

def Comparisons (strict : Bool) (e : Env) (w : World S) (src : Source) (x : V)
    (d : Duration) (neg : Bool) (z : World S) :=
  ∃ t, CompareCall strict e w src x d true (orient neg 1) t ∧
       CompareCall strict e t src x d false (orient (!neg) 1) z

theorem compareOne (strict first : Bool) {n : Int} (home : Context e .compare w)
    (ready : Prepared e.base e.objectFn w src.input x) (arg : operand src = some d)
    (valid : d.valid = true) (exact : (Literal.integer n).Exact)
    (hit : DurationOrder.Computes (if first then d else blank)
      (if first then blank else d) (.number n)) :
    ∃ z, CompareCall strict e w src x d first n z ∧ w.extendsHeap z := by
  obtain ⟨_,_,init,wt⟩ := empty strict home
  obtain ⟨_,both,tz⟩ := two (home.keep wt) (ready.later wt) arg valid init.slot first
  exact ⟨_,⟨home.live.resolved strict,home.live.callable,⟨_,_,init,both⟩,hit,bound _ _ _,exact⟩,
    World.append wt tz⟩

theorem comparisons (strict : Bool) (home : Context e .compare w)
    (ready : Prepared e.base e.objectFn w src.input x) (arg : operand src = some d)
    (valid : d.valid = true) (ok : ordered neg d = true) :
    ∃ z, Comparisons strict e w src x d neg z ∧ w.extendsHeap z := by
  have exact (flag : Bool) : (Literal.integer (orient flag 1)).Exact :=
    Literal.exact_value (by cases flag <;> rfl)
  rw [ordered,decide_eq_true_eq] at ok
  have left := DurationOrder.computes valid (a := d) (b := blank) rfl
  have right := DurationOrder.computes (a := blank) rfl valid
  rw [ok.1] at left
  rw [ok.2] at right
  obtain ⟨_,one,wt⟩ := compareOne strict true home ready arg valid (exact neg) left
  obtain ⟨_,other,tz⟩ := compareOne strict false (home.keep wt) (ready.later wt) arg valid
    (exact (!neg)) right
  exact ⟨_,⟨_,one,other⟩,World.append wt tz⟩

end JsProof.Test262.TemporalDurationPeak
