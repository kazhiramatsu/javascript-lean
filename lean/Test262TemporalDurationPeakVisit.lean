import Test262TemporalDurationPeakArithmetic

/-!
Destructure each array element, bind the argument and description, and enter the operation selected by the parsed loop. Compare performs two complete calls per row.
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
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V} {m : Mode} {e : Env} {edit : Bool} {src : Source} {vs : List V}

structure Active (e : Env) (m : Mode) (i : ObjectId) (w : World S) : Prop where
  home : Context e m w
  lhs : m.math = true → Stored e.base w i (.duration blank)

theorem Active.keep (h : Active e m i w) (ext : w.extendsHeap t) : Active e m i t :=
  ⟨h.home.keep ext,fun eq => (h.lhs eq).keep ext⟩

def Outcome (strict : Bool) (e : Env) (i : ObjectId) (w : World S) (src : Source)
    (x : V) (d : Duration) (neg : Bool) (z : World S) : Mode → Prop
  | .compare => Comparisons strict e w src x d neg z
  | .factory => ∃ k t, Built e w src x d k t ∧ Observed strict e t k d true neg z
  | .plus => Arithmetic strict e i w src x d false neg z
  | .minus => Arithmetic strict e i w src x d true neg z

theorem outcome (strict : Bool) (h : Active e m i w)
    (ready : Prepared e.base e.objectFn w src.input x) (arg : operand src = some d)
    (peak : Peak neg d) (ok : works m neg d = true) :
    ∃ z, Outcome strict e i w src x d neg z m ∧ w.extendsHeap z := by
  unfold works at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨_,ok⟩ := ok
  have valid := peak.stored.output
  cases m with
  | compare => exact comparisons strict h.home ready arg valid ok
  | factory =>
    obtain ⟨_,_,made,wt⟩ := build h.home ready arg valid
    obtain ⟨_,read,tz⟩ := observe strict (home := h.home.keep wt) made.slot (measured (edit := true) ok)
    exact ⟨_,⟨_,_,made,read⟩,World.append wt tz⟩
  | plus => exact arithmetic strict (sub := false) h.home (h.lhs rfl) ready arg valid ok
  | minus => exact arithmetic strict (sub := true) h.home (h.lhs rfl) ready arg valid ok

def Visit (strict : Bool) (e : Env) (m : Mode) (i : ObjectId) (neg : Bool)
    (row : Row) (pair : V) (w z : World S) :=
  ∃ j x d, pair = .object j ∧ Destructure w j x (label row) ∧
    Bound strict "arg" x ∧ Bound strict "descr" (label row) ∧
    Resolved strict w.heap e.base.root e.base.fn m.site.target ∧
    e.base.calls e.base.fn = true ∧ operand row.arg = some d ∧
    Peak neg d ∧ Outcome strict e i w row.arg x d neg z m

theorem visit (strict : Bool) (h : Active e m i w) (ready : Unpack e.base e.objectFn w row y)
    (ok : accepts m neg row = true) :
    ∃ t, Visit strict e m i neg row y w t ∧ w.extendsHeap t := by
  obtain ⟨x,j,eq,arg,items⟩ := ready
  cases read : operand row.arg with
  | none => rw [accepts,read] at ok; cases ok
  | some d =>
    rw [accepts,read,Option.any_some] at ok
    have hit := ok
    unfold works at hit
    rw [Bool.and_eq_true] at hit
    have peak := magnitude_ok hit.1
    obtain ⟨_,ran,ext⟩ := outcome strict h arg read peak ok
    exact ⟨_,⟨_,_,_,eq,TemporalDurationLimit.destructure items,bound _ _ _,bound _ _ _,
      h.home.live.resolved strict,h.home.live.callable,read,peak,ran⟩,ext⟩

end JsProof.Test262.TemporalDurationPeak
