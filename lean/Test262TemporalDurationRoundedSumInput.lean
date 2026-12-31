import Test262TemporalDurationRoundedSumRealm

/-!
Read the constructor constant and the arithmetic property expressions as JavaScript Numbers. Track the difference between the signed input and the operand adjusted for subtraction.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRoundedSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DurationRoundedSum
open Objects.Temporal.SubsecondShift (maximum)
open Rounding (orient)
open Resolution (field Captured save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
open TemporalRound (Held)
open TemporalRelativeType (point)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {e : Env} {n out : Int} {diff next : Nat} {txt : Text}

def ctor : Input :=
  ⟨.duration,[.integer 0,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0,
    .integer 0,.integer 0,.integer maximum,.integer 0]⟩

structure Constructed (strict : Bool) (e : Env) (w : World S) (i : ObjectId)
    (t : World S) : Prop where
  target : Resolved strict w.heap e.r.root e.r.ctor (.ctor "Duration")
  callable : e.r.calls e.r.ctor = true
  read : IntrinsicOwn.Reads w.heap e.slots.number (key "MAX_SAFE_INTEGER")
    (TemporalSubsecondShift.safeValue false)
  input : ctor.Valid (.duration (single maximum))
  build : Make e.r w (.duration (single maximum)) i t
  result : Stored e.r t i (.duration (single maximum))

theorem construct (strict : Bool) (h : Context e sub w) :
    ∃ i t, Constructed strict e w i t ∧ w.extendsHeap t := by
  have args : ctor.Valid (.duration (single maximum)) := TemporalConstruct.valid rfl
  obtain ⟨_,_,made,stored,ext⟩ := make_duration e.r w (d := single maximum) args.2.2.2
  exact ⟨_,_,⟨resolved _ (.ctor h.heap.main.first),h.access.canConstruct,h.heap.max.read,
    args,made,stored⟩,ext⟩

def delta (sub : Bool) (diff : Nat) : Int := orient sub (maximum - diff)
def offset (sub : Bool) (diff : Nat) : Int := if sub then diff else -(diff : Int)

def bag (n : Int) : Bag := [(.microseconds,.int n)]

def good (sub : Bool) (n : Int) :=
  TemporalDurationExactSum.precise n && TemporalTypes.validDuration (bag n) sub &&
    decide (duration (bag n) = single n) && signs sub (single n)

structure Safe (sub : Bool) (n : Int) : Prop where
  number : (Literal.integer n).Exact
  reads : TemporalTypes.validDuration (bag n) sub = true
  input : duration (bag n) = single n
  stored : Saved (adjust sub (single n)) (adjust sub (single n))
  exact : (adjust sub (single n)).normalized = orient sub (single n).normalized
  unit : DurationTime.largest (adjust sub (single n)) = DurationTime.largest (single n)

theorem safe (ok : good sub n = true) : Safe sub n := by
  rw [good,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨arg,obj⟩,eq⟩,sgn⟩ := ok
  unfold signs at sgn
  dsimp only at sgn
  rw [decide_eq_true_eq] at sgn
  exact ⟨TemporalDurationExactSum.exactInt arg,obj,of_decide_eq_true eq,
    Resolution.saved sgn.1,sgn.2.1,sgn.2.2⟩

def suitable (sub : Bool) (diff next : Nat) :=
  good sub (delta sub diff) && good sub next &&
  TemporalDurationExactSum.precise (offset sub diff) &&
  decide (JSONDecimal.add (.ofInt (orient sub maximum)) (.ofInt (offset sub diff)) =
    some (.ofInt (delta sub diff)))

structure Arguments (e : Env) (w : World S) (sub : Bool) (diff next : Nat) : Prop where
  read : IntrinsicOwn.Reads w.heap e.slots.number (key (TemporalSubsecondShift.name sub))
    (TemporalSubsecondShift.safeValue sub)
  literal : (Literal.integer (offset sub diff)).Exact
  addition : JSONDecimal.Adds (.ofInt (orient sub maximum)) (.ofInt (offset sub diff))
    (.ofInt (delta sub diff))
  first : Safe sub (delta sub diff)
  second : Safe sub next

theorem arguments (h : Context e sub w) (ok : suitable sub diff next = true) :
    Arguments e w sub diff next := by
  rw [suitable,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨?_,TemporalDurationExactSum.exactInt ok.1.2,JSONDecimal.add_iff.mp
    (of_decide_eq_true ok.2),safe ok.1.1.1,safe ok.1.1.2⟩
  cases sub
  · exact h.heap.max.read
  · exact h.min.read

end JsProof.Test262.TemporalDurationRoundedSum
