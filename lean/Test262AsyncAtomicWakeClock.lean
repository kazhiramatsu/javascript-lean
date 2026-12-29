import Test262CompoundNumbers
import Test262NumberText
import Test262AsyncAtomicExpiry

/-!
An external monotonic clock is sampled twice. JavaScript subtracts binary64 values and Test262 reports a string. The parent parses that string for its mixed relational comparison. Expiry alone cannot impose a value on the two samples.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

/-- The stamps come from the worker realm. They are not inferred from
the time the parent happens to read its mailbox. -/
structure Clock where
  start : Number
  finish : Number
  deriving Lean.ToExpr, Repr

def Clock.valid (c : Clock) :=
  c.start.isFinite && c.finish.isFinite && c.start.ge .posZero && c.finish.ge c.start

def Clock.delta (c : Clock) := Compound.ArithmeticNumber.run c.finish c.start .sub

def limit := Number.ofNat 200

structure Sample where
  duration : Number
  report : Text
  deriving Lean.ToExpr, Repr

def Sample.lapse (r : Sample) : Option Bool := do
  let value ← NumericText.toNumber r.report
  pure (value.ge limit)

def measure (c : Clock) : Option Sample := do
  guard c.valid
  let d ← c.delta
  let text ← NumberText.render d
  guard (Datum.text text).truth
  pure ⟨d,text⟩

structure Measured (c : Clock) (r : Sample) : Prop where
  clock : c.valid = true
  subtraction : Compound.ArithmeticNumber.run c.finish c.start .sub = some r.duration
  formatted : NumberText.render r.duration = some r.report
  delivered : (Datum.text r.report).truth = true

theorem measure_iff : measure c = some r ↔ Measured c r := by
  constructor
  · intro ok
    obtain ⟨_,valid,more⟩ := unpack ok
    obtain ⟨d,sub,more⟩ := unpack more
    obtain ⟨text,printed,more⟩ := unpack more
    obtain ⟨_,ready,done⟩ := unpack more
    cases done
    exact ⟨GeneratorMeta.guarded valid,sub,printed,GeneratorMeta.guarded ready⟩
  · rintro ⟨ok,sub,printed,truth⟩
    rw [measure,Clock.delta,ok]
    refine repack (x := ()) rfl ?_
    refine repack sub ?_
    refine repack printed ?_
    rw [truth]; rfl

theorem Measured.roundtrip (ok : Measured c r) :
    NumericText.toNumber r.report = some (NumberText.canonical r.duration) :=
  NumberText.roundtrip ok.formatted

theorem Measured.compare (ok : Measured c r) :
    r.lapse = some ((NumberText.canonical r.duration).ge limit) := by
  rw [Sample.lapse,ok.roundtrip]
  rfl

theorem Measured.integer (ok : Measured c r) (eq : r.duration = .ofNat n) :
    r.lapse = some (decide (n ≥ 200)) := by
  rw [ok.compare,eq,NumberText.canonical]
  split
  next zero =>
    cases (Number.natural_zero_iff n).mp zero
    rfl
  next => rw [limit,Number.natural_ge_bound n (by decide)]

def boundary : Clock := ⟨.ofNat 1,.ofNat 201⟩
def short : Clock := ⟨.ofNat 1,.ofNat 200⟩
def atLimit : Sample := ⟨.ofNat 200,ascii "200"⟩
def tooSoon : Sample := ⟨.ofNat 199,ascii "199"⟩

theorem lower_edge : Measured boundary atLimit ∧ atLimit.lapse = some true := by
  have measured : Measured boundary atLimit := measure_iff.mp (by kernel_rfl)
  exact ⟨measured,measured.integer (n := 200) rfl⟩

theorem short_edge : Measured short tooSoon ∧ tooSoon.lapse = some false := by
  have measured : Measured short tooSoon := measure_iff.mp (by kernel_rfl)
  exact ⟨measured,measured.integer (n := 199) rfl⟩

end JsProof.Test262.AsyncAtomicWake
