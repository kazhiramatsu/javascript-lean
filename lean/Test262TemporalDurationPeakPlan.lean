import Test262TemporalDurationPeakAmount

/-!
All four programs take the input to exactly the same time boundary. The from and subtract scripts replace all three calendar units with zero. Compare places the input on both sides of an empty duration.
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
  {neg sub strict : Bool} {d a b c : Duration} {row : Row} {ys : List Row} {x y : V}

inductive Mode where
  | factory | compare | plus | minus
  deriving DecidableEq, Lean.ToExpr

def Mode.op : Mode → TemporalInvalid.Op
  | .factory => .fromString
  | .compare => .compare
  | .plus => .add
  | .minus => .subtract

def Mode.site (m : Mode) : Site := ⟨.duration,m.op⟩

def Mode.edit : Mode → Bool
  | .factory | .minus => true
  | _ => false

def Mode.math : Mode → Bool
  | .plus | .minus => true
  | _ => false

def Mode.subtract (m : Mode) := decide (m = .minus)
def Mode.sign (m : Mode) (neg : Bool) := if m.subtract then !neg else neg

def replacement : Fields := [("weeks",.integer 0),("months",.integer 0),("years",.integer 0)]
def patch (d : Duration) := TemporalDurationReject.merge d replacement

theorem patch_exact (d : Duration) :
    patch d = {d with years := 0,months := 0,weeks := 0} ∧
    (patch d).normalized = d.normalized ∧ fixed (patch d) = true := by
  exact ⟨rfl,rfl,rfl⟩

def magnitudeOK (neg : Bool) (d : Duration) :=
  decide (save d = some d ∧ d.normalized = limit neg)

def measures (neg : Bool) (edit : Bool) (d : Duration) :=
  let y := if edit then patch d else d
  magnitudeOK neg d && magnitudeOK neg y && fixed y

def ordered (neg : Bool) (d : Duration) :=
  decide (DurationOrder.resolve d {} = .number (orient neg 1) ∧
    DurationOrder.resolve {} d = .number (orient (!neg) 1))

def timeOK (neg sub : Bool) (d : Duration) :=
  TemporalDurationExcess.signs sub d &&
  (sum {} sub d).any (measures (if sub then !neg else neg) sub)

def works (m : Mode) (neg : Bool) (d : Duration) :=
  magnitudeOK neg d && match m with
  | .compare => ordered neg d
  | .factory => measures neg true d
  | .plus => timeOK neg false d
  | .minus => timeOK neg true d

def accepts (m : Mode) (neg : Bool) (row : Row) :=
  (operand row.arg).any (works m neg)

theorem magnitude_ok (h : magnitudeOK neg d = true) : Peak neg d := by
  rw [magnitudeOK,decide_eq_true_eq] at h
  exact ⟨Resolution.saved h.1,h.2⟩

def Measured (neg edit : Bool) (d : Duration) :=
  Peak neg d ∧ Total (if edit then patch d else d) neg

theorem measured {edit} (h : measures neg edit d = true) : Measured neg edit d := by
  unfold measures at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  exact ⟨magnitude_ok h.1.1,total (magnitude_ok h.1.2) h.2⟩

end JsProof.Test262.TemporalDurationPeak
