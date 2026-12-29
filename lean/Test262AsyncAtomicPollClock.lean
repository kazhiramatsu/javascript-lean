import Test262AsyncAtomicPollOrders
import Test262AsyncAtomicWakeClock

/-!
Use the worker clock arithmetic for the script's own strict greater-than test. A poll checks its deadline before inspecting the lexical outcome, including after the callback assigned a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

open AsyncAtomicWake (Clock)

def limit := Number.ofNat 1000

def over (start now : Number) : Option Bool := do
  let c : Clock := ⟨start,now⟩
  guard c.valid
  let d ← c.delta
  pure (d.gt limit)

structure Timed (start now : Number) (late : Bool) : Prop where
  monotone : (Clock.mk start now).valid = true
  compared : ∃ d, Compound.ArithmeticNumber.run now start .sub = some d ∧
    d.gt limit = late

theorem over_iff : over start now = some late ↔ Timed start now late := by
  constructor
  · intro ok
    obtain ⟨_,valid,more⟩ := unpack ok
    obtain ⟨d,sub,endStep⟩ := unpack more
    exact ⟨GeneratorMeta.guarded valid,d,sub,Option.some.inj endStep⟩
  · rintro ⟨ok,d,sub,rfl⟩
    rw [over]
    dsimp only
    rw [ok]
    exact repack (x := ()) rfl (repack sub rfl)

theorem Timed.exact (ok : Timed start now late)
    (duration : Compound.ArithmeticNumber.run now start .sub = some (.ofNat n)) :
    late = decide (n > 1000) := by
  obtain ⟨d,sub,answer⟩ := ok.compared
  cases Option.some.inj (duration.symm.trans sub)
  exact answer.symm.trans (Number.natural_gt_bound _ (by decide))

def t0 := Number.ofNat 1
def edge := Number.ofNat 1001
def past := Number.ofNat 1002

theorem beginning : Timed t0 t0 false := over_iff.mp (by kernel_rfl)
theorem boundary : Timed t0 edge false := over_iff.mp (by kernel_rfl)
theorem exceeded : Timed t0 past true := over_iff.mp (by kernel_rfl)

structure Program where
  kind : Kind
  expected : List Text
  deriving Repr, Lean.ToExpr

inductive Decision where
  | later
  | complete
  | deadline
  | assertion
  deriving Repr, Lean.ToExpr, DecidableEq

def reaction (p : Program) (late : Bool) (reply : Option (List Text)) : Decision :=
  if late then .deadline
  else match reply with
  | none => .later
  | some actual =>
    match p.kind with
    | .single => if actual = p.expected then .complete else .later
    | .group _ =>
      if actual.isEmpty then .later else
      if actual = p.expected then .complete else .assertion

def poll (p : Program) (start now : Number) (s : State) : Option Decision := do
  pure (reaction p (← over start now) s.reply)

theorem first (p : Program) (ok : Timed start now late) (pending : State.reply s = none) :
    poll p start now s = some (if late then .deadline else .later) := by
  rw [poll,over_iff.mpr ok,pending]
  cases late <;> rfl

theorem finalCheck {p : Program} (expected : p.expected = p.kind.results)
    (ok : Timed start now late) (ready : State.reply s = some p.kind.results) :
    poll p start now s = some (if late then .deadline else .complete) := by
  rw [poll,over_iff.mpr ok,ready]
  cases late with
  | true => rfl
  | false =>
    change some (reaction p false (some p.kind.results)) = some .complete
    rw [reaction,expected]
    cases p.kind <;> rfl

def Decision.calls : Decision → List (List Text)
  | .deadline => [[ascii "Test timed out"]]
  | .complete => [[]]
  | _ => []

def Decision.tests (d : Decision) (k : Kind) : Nat :=
  if d = .complete then match k with
    | .single => 1
    | .group _ => 4
  else 1

end JsProof.Test262.AsyncAtomicPoll
