import Test262TemporalSpanSeriesObserve

/-!
A successful source evaluation identifies the constructor or factory,
checks its literal input and preserves the zone used for date arithmetic.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {S : Type} {w v t z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict : Bool} {q : Query}

inductive Source where
  | ctor (input : Input)
  | fromISO (family : Family) (s : Text)
  deriving Repr, Lean.ToExpr

def Source.family : Source → Family
  | .ctor x => x.family
  | .fromISO f _ => f

/-- Restrict a zero zone to the UTC identifier. This prevents
identifying a named UTC zone with a numeric +00:00 zone by accident. -/
def compatible (x : Input) (p : Point) :=
  if x.family = .zonedDateTime ∧ p.offset = 0 then
    decide (TemporalConstruct.atIndex x.args 1 = some (.text ISO.utcId)) else true

def Source.point : Source → Option Point
  | .ctor x => do
    let p ← TemporalRound.prepare x
    guard (compatible x p)
    return p
  | .fromISO .time s => (TemporalPrecision.Source.fromTime s).point
  | .fromISO f s => do
    let st ← ISO.Bounds.read f s
    guard (st.valid && decide (st.zone ≠ some 0))
    return ⟨st.payload,ISO.Bounds.zoneNS st.zone⟩

inductive Built : Source → Point → Prop where
  | ctor : TemporalRound.Converted x p → compatible x p = true → Built (.ctor x) p
  | time : TemporalPrecision.Built (.fromTime s) p → Built (.fromISO .time s) p
  | date {f : Family} : ISO.Bounds.read f s = some st → st.valid = true → st.zone ≠ some 0 →
      Built (.fromISO f s) ⟨st.payload,ISO.Bounds.zoneNS st.zone⟩

def Path (strict : Bool) (m : Host) (w : World S) : Source → Prop
  | .ctor x => Resolved strict w.heap m.base.root (m.ctor x.family) (.ctor x.family.name)
  | .fromISO f _ =>
    Resolved strict w.heap m.base.root (m.factory f) (.method f.name false "from")

theorem path {s : Source} (api : Api m s.family w) (strict : Bool) : Path strict m w s := by
  cases s with
  | ctor => exact resolved strict (.ctor api.root)
  | fromISO => exact resolved strict (.method api.root api.static)

theorem built {s : Source} (ok : s.point = some a) :
    Built s a ∧ a.payload.valid = true := by
  cases s with
  | ctor x =>
    obtain ⟨p,hit,ok⟩ := Exact.next ok
    obtain ⟨_,eq,ok⟩ := Exact.next ok
    cases ok
    have h := TemporalRound.converted hit
    exact ⟨.ctor h (GeneratorMeta.guarded eq),h.valid⟩
  | fromISO f s =>
    rcases Decidable.em (f = .time) with isTime | isTime
    · subst f
      have h := TemporalPrecision.built (source := .fromTime s) ok
      exact ⟨.time h.1,h.2.2⟩
    have read : (do
        let st ← ISO.Bounds.read f s
        guard (st.valid && decide (st.zone ≠ some 0))
        return Point.mk st.payload (ISO.Bounds.zoneNS st.zone)) = some a := by
      cases f <;> first | exact ok | exact False.elim (isTime rfl)
    obtain ⟨st,hit,read⟩ := Exact.next read
    obtain ⟨_,eq,read⟩ := Exact.next read
    cases read
    obtain ⟨valid,zone⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded eq)
    exact ⟨.date hit valid (of_decide_eq_true zone),(Bool.and_eq_true_iff.mp valid).2⟩

end JsProof.Test262.TemporalSpanSeries
