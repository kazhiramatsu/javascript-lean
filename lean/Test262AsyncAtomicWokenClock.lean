import Test262AsyncAtomicWokenLine

/-!
The source limit is ten thousand milliseconds. Distinguish a failed strict lapse test from a missed notification, with a certified report round trip.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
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

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)


def limit := Number.ofNat 10000

theorem finite (v : View) :
    AsyncAtomicDeadline.Finite 10000 ∧
    AtomicCell.integer v.format (v.word 0) = some 0 ∧
    AtomicImmediate.clamp limit = .positive limit ∧
    AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
      (inspected v.layout 0).reply.result (AtomicImmediate.clamp limit) = none :=
  ⟨AsyncAtomicDeadline.finite_iff.mp (by kernel_rfl),
    (AsyncAtomicRace.infinite v).1,by kernel_rfl,by cases v <;> rfl⟩

def timely (r : Sample) : Option Bool := do
  let value ← NumericText.toNumber r.report
  pure (value.lt limit)

def under (r : Sample) := (NumberText.canonical r.duration).lt limit

theorem compare (sampled : Measured c r) : timely r = some (under r) :=
  repack sampled.roundtrip rfl

theorem natural (ok : Measured c r) (eq : r.duration = .ofNat n) :
    timely r = some (decide (n < 10000)) := by
  rw [compare ok,under,eq,NumberText.canonical]
  split
  next zero =>
    cases (Number.natural_zero_iff n).mp zero
    rfl
  next => rw [limit,Number.natural_lt_bound n (by decide)]

def edge : Clock := ⟨.ofNat 10,.ofNat 10010⟩
def atLimit : Sample := ⟨.ofNat 10000,ascii "10000"⟩

theorem reached : Measured edge atLimit ∧ timely atLimit = some false := by
  have valid : Measured edge atLimit := AsyncAtomicWake.measure_iff.mp (by kernel_rfl)
  exact ⟨valid,natural (n := 10000) valid rfl⟩

theorem earlier :
    Measured AsyncAtomicWake.boundary AsyncAtomicWake.atLimit ∧
    timely AsyncAtomicWake.atLimit = some true :=
  ⟨AsyncAtomicWake.lower_edge.1,natural (n := 200) AsyncAtomicWake.lower_edge.1 rfl⟩

def reports (r : Sample) (o : Order) := [r.report,o.status]

theorem truthy (ok : Measured c r) (o : Order) :
    ∀ x ∈ reports r o, (Datum.text x).truth = true := by
  intro x member
  cases member with
  | head => exact ok.delivered
  | tail _ rest =>
    cases rest with
    | head => cases o <;> rfl
    | tail _ nothing => cases nothing

theorem readable (o : Order) (p : Place) (matchPlace : o.atPlace p) :
    o = .early ↔ p = .missed := by
  cases o with
  | early => exact ⟨fun _ => matchPlace,fun _ => rfl⟩
  | won | expiredFirst =>
    exact ⟨(fun impossible => by cases impossible),fun bad => False.elim (matchPlace bad)⟩

end JsProof.Test262.AsyncAtomicWoken
