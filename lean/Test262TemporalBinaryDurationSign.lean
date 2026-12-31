import Test262TemporalBinaryDurationInvoke

/-!
Subtraction allocates a fresh negated object after conversion. Its normalized time has the requested sign and its largest unit does not change.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text} {m : Method}

/-- CreateNegatedTemporalDuration changes each coefficient separately.
    No calendar or sub-day contributions may be lost here. -/
def negate (d : Duration) : Duration :=
  ⟨-d.years,-d.months,-d.weeks,-d.days,-d.hours,-d.minutes,-d.seconds,
    -d.milliseconds,-d.microseconds,-d.nanoseconds⟩

def sign (sub : Bool) (d : Duration) := if sub then negate d else d

def canSign (sub : Bool) (d : Duration) : Bool :=
  let q := sign sub d
  decide (q.days = 0 ∧ q.normalized = Rounding.orient sub d.normalized ∧
    DurationTime.largest q = DurationTime.largest d) &&
    (!sub || decide (Resolution.save q = some q))

inductive Signed (r : Realm) (w : World S) (j : ObjectId) (d : Duration) :
    Bool → ObjectId → World S → Prop where
  | keep : Signed r w j d false j w
  | reverse {k : ObjectId} {t : World S} : Resolution.Saved (negate d) (negate d) →
      Created r w (point (negate d)) k t → Signed r w j d true k t

structure Adjusted (r : Realm) (w : World S) (j : ObjectId) (d : Duration) (sub : Bool)
    (k : ObjectId) (t : World S) : Prop where
  step : Signed r w j d sub k t
  slot : Held r t (point (sign sub d)) k
  noDays : (sign sub d).days = 0
  exact : (sign sub d).normalized = Rounding.orient sub d.normalized
  largest : DurationTime.largest (sign sub d) = DurationTime.largest d

theorem adjust (held : Held r w (point d) j) (ok : canSign sub d = true) :
    ∃ k t, Adjusted r w j d sub k t ∧ w.extendsHeap t := by
  rw [canSign,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨days,ns,unit⟩,safe⟩ := ok
  cases sub with
  | false => exact ⟨_,_,⟨.keep,held,days,ns,unit⟩,World.unchanged _⟩
  | true =>
    have saved : Resolution.Saved (negate d) (negate d) := Resolution.saved (of_decide_eq_true safe)
    obtain ⟨k,t,made,out,ext⟩ := TemporalRound.create r w (p := point (negate d)) saved.output
    exact ⟨k,t,⟨.reverse saved made,out,days,ns,unit⟩,ext⟩

def Prepare (r : Realm) (w : World S) (j : ObjectId) (a : Bag) (d : Duration)
    (sub : Bool) (v : World S) :=
  ∃ k u l, Convert r w j a d k u ∧ Adjusted r u k d sub l v

theorem prepare (h : Global r fn m w) (obj : Prepared r fn w (input a) (.object j))
    (good : Converted a d) (ok : canSign sub d = true) :
    ∃ z, Prepare r w j a d sub z ∧ w.extendsHeap z := by
  obtain ⟨k,u,x,wu⟩ := convertArg h obj good
  obtain ⟨l,z,y,uz⟩ := adjust x.held ok
  exact ⟨z,⟨k,u,l,x,y⟩,World.append wu uz⟩

end JsProof.Test262.TemporalBinaryDuration
