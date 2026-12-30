import Test262TemporalOptionalFields

/-!
Both records are normalized independently. Arithmetic and elapsed-time
operations then use the same exact rules as fully supplied arguments.
ZonedDateTime uses hours by default and PlainDateTime uses days.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

inductive Assertion where
  | primitive | equals | duration
  deriving Lean.ToExpr

def Assertion.helper : Assertion → Bool
  | .duration => true
  | _ => false

def shifted (op : TemporalInvalid.Op) := op == .add || op == .subtract

def permitted (s : Site) :=
  let span := s.family == Family.duration
  let clock := [.time,.dateTime,.zonedDateTime].contains s.family
  match s.op with
  | .fromString | .compare => span || clock
  | .equals | .since | .until => clock
  | .add | .subtract => s.family != Family.monthDay
  | .toPlainDateTime | .toZonedDateTime => s.family == Family.date
  | .withPlainTime => s.family == Family.dateTime || s.family == Family.zonedDateTime
  | _ => false

def defaultUnit : Family → Options.Measure
  | .dateTime => .day
  | _ => .hour

def arithmetic (sub : Bool) (a : Payload) : Payload → Option ISO.Result
  | .duration d => (DurationTime.shift a sub d).map (fun v => .value ⟨v,.utc⟩)
  | _ => none

def compute (s : Site) (b : Option Fixture) (v : Payload) : Option ISO.Result :=
  match s.op with
  | .fromString => some (.value ⟨v,.utc⟩)
  | .compare => ISO.compareEqual ⟨v,.utc⟩ ⟨v,.utc⟩
  | op => do
    let a ← other b .bound
    if shifted op then arithmetic (op == .subtract) a v
    else if op = .since ∨ op = .until then do
      let d ← Exact.compute (op == .since) (defaultUnit s.family) a v
      return .value ⟨.duration d,.utc⟩
    else TemporalText.applyMember op ⟨a,.utc⟩ ⟨v,.utc⟩

inductive Member (f : Family) (a v : Payload) (op : TemporalInvalid.Op) :
    ISO.Result → Prop where
  | adds : shifted op = true → v = .duration d →
      DurationTime.Shift (op == .subtract) d a y → Member f a v op (.value ⟨y,.utc⟩)
  | elapsed : (op = .since ∨ op = .until) →
      Exact.Result (op == .since) (defaultUnit f) a v d →
      Member f a v op (.value ⟨.duration d,.utc⟩)
  | other : shifted op = false → ¬ (op = .since ∨ op = .until) →
      TemporalText.applyMember op ⟨a,.utc⟩ ⟨v,.utc⟩ = some out →
      Member f a v op out

inductive Computed (s : Site) (b : Option Fixture) (v : Payload) : ISO.Result → Prop where
  | direct : s.op = .fromString → Computed s b v (.value ⟨v,.utc⟩)
  | compare : s.op = .compare → Computed s b v (.comparison 0)
  | member : s.op.proto = true → other b .bound = some a →
      Member s.family a v s.op out → Computed s b v out

variable {s : Site} {b : Option Fixture} {v : Payload} {out : ISO.Result}

theorem computed (hit : compute s b v = some out) : Computed s b v out := by
  unfold compute at hit
  split at hit
  next op => cases hit; exact .direct op
  next op =>
    obtain ⟨_,result⟩ := ISO.comparison_iff.mp hit
    rw [result]; exact .compare op
  next op skipFrom skipCmp =>
    obtain ⟨a,value,hit⟩ := Exact.next hit
    have proto : s.op.proto = true := by cases eq : s.op <;> first | rfl | exact (skipFrom eq).elim | exact (skipCmp eq).elim
    refine .member proto value ?_
    split at hit
    next uses =>
      unfold arithmetic at hit
      split at hit
      next d _ =>
        cases h : DurationTime.shift a (s.op == .subtract) d <;> rw [h] at hit
        · cases hit
        cases hit
        exact .adds uses rfl (DurationTime.shifted h)
      next => cases hit
    next no =>
      split at hit
      next diff =>
        obtain ⟨_,ok,hit⟩ := Exact.next hit
        cases hit
        exact .elapsed diff (Exact.computed ok)
      next rest => exact .other (Bool.eq_false_iff.mpr no) rest hit

end JsProof.Test262.TemporalOptional
