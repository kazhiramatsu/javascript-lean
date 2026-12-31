import Test262TemporalDurationPeakCompare

/-!
The zero receiver persists across the entire table. Convert the argument, allocate a negated copy only for subtraction, balance at the selected largest unit and then observe the new result.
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

open TemporalDurationExcess (Sign signs adjust action)

def Mode.method (sub : Bool) := if sub then Mode.minus else .plus

structure Math (sub : Bool) (d : Duration) (neg : Bool) (out : Duration) : Prop where
  signed : Saved (adjust sub d) (adjust sub d)
  time : (adjust sub d).normalized = orient sub d.normalized
  largest : DurationTime.largest (adjust sub d) = DurationTime.largest d
  balanced : Sum blank sub d out
  measured : Measured (if sub then !neg else neg) sub out

variable {out : Duration}

theorem math (ok : timeOK neg sub d = true) : ∃ out, Math sub d neg out := by
  rw [timeOK,Bool.and_eq_true] at ok
  obtain ⟨sign,hit⟩ := ok
  unfold signs at sign
  dsimp only at sign
  rw [decide_eq_true_eq] at sign
  cases eq : sum blank sub d with
  | none => rw [eq] at hit; cases hit
  | some out =>
    rw [eq,Option.any_some] at hit
    exact ⟨_,Resolution.saved sign.1,sign.2.1,sign.2.2,DurationTime.summed eq,measured hit⟩

structure Arithmetic (strict : Bool) (e : Env) (i : ObjectId) (w : World S)
    (src : Source) (x : V) (d : Duration) (sub neg : Bool) (z : World S) : Prop where
  member : MemberLookup e.base (action sub) w i
  enter : Enters (action sub) w i [x]
  trace : ∃ j t u out v k, Built e w src x d j t ∧ Sign e.base d t sub u ∧
    Math sub d neg out ∧ Make e.base u (.duration out) k v ∧ k ≠ i ∧ k ≠ j ∧
    Observed strict e v k out sub (if sub then !neg else neg) z
  unchanged : Stored e.base z i (.duration blank)

theorem reverseSign (r : Realm) (w : World S) (h : Math sub d neg out) :
    ∃ t, Sign r d w sub t ∧ w.extendsHeap t := by
  cases sub with
  | false => exact ⟨_,.retain,World.unchanged _⟩
  | true =>
    obtain ⟨_,_,step,_,ext⟩ := make_duration r w h.signed.output
    exact ⟨_,.reverse step,ext⟩

theorem arithmetic (strict : Bool) (home : Context e (Mode.method sub) w)
    (lhs : Stored e.base w i (.duration blank))
    (ready : Prepared e.base e.objectFn w src.input x) (arg : operand src = some d)
    (valid : d.valid = true) (ok : timeOK neg sub d = true) :
    ∃ z, Arithmetic strict e i w src x d sub neg z ∧ w.extendsHeap z := by
  obtain ⟨out,law⟩ := math ok
  have receiver : TemporalInvalid.Ready e.base w (action sub).family i := lhs.ready
  have live : Live e.base (action sub) w := by cases sub <;> exact home.live
  obtain ⟨_,t,built,wt⟩ := build home ready arg valid
  obtain ⟨u,swap,tu⟩ := reverseSign e.base t law
  have wu := World.append wt tu
  obtain ⟨_,_,made,slot,uv⟩ := make_duration e.base u law.balanced.valid
  have wv := World.append wu uv
  obtain ⟨_,shown,vz⟩ := observe strict (home.keep wv) slot law.measured
  have wz := World.append wv vz
  exact ⟨_,⟨receiver.method live (by cases sub <;> rfl),TemporalInvalid.enters receiver _,
    ⟨_,_,_,_,_,_,built,swap,law,made,TemporalDurationExactSum.fresh (lhs.keep wu) made,
      TemporalDurationExactSum.fresh (built.slot.keep tu) made,shown⟩,lhs.keep wz⟩,wz⟩

end JsProof.Test262.TemporalDurationPeak
