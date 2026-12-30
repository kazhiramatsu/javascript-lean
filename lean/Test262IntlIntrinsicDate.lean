import Test262IntlIntrinsicCreate
import ObjectIntlDateReceiverGate
import NumberPrecision

/-!
Date.prototype.toLocaleString, toLocaleDateString and toLocaleTimeString. Every evaluation uses its own Date and current reading. Past allocation and mutation are retained. For the length assertion, three nonempty partition pieces suffice in every time zone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIntrinsic
open Values Objects


open Intl.DateReceiver (Method run allocated current)
open Dates.CallNow (Reading)
open Intl.Intrinsic (Route)

def ticks (h : Memory) (clock : Reading) :=
  allocated (Dates.World.mk h (fun _ => none)) 0 (.finite clock.milliseconds)

def advance (p : Bool) (h : Memory) (clock : Reading) :=
  after .date p (ticks h clock).heap

structure Dated (p : Bool) (h : Memory) (clock : Reading) (m : Method) : Prop where
  slot : (ticks h clock).internal h.nodes.length = some (.finite clock.milliseconds)
  method : ∀ next, run m (ticks h clock) (.object h.nodes.length) (if p then
    [Route.date.locales true] else []) next =
    next m.need m clock.milliseconds (if p then [Route.date.locales true] else []) (ticks h clock)
  prepared : Entered .date p (ticks h clock).heap
  persistent : Live .date p (advance p h clock)

theorem dated {p h} (liveNow : Live .date p h) (clock : Reading) (m : Method) :
    Dated p h clock m := by
  have step : Entered .date p (ticks h clock).heap :=
    entered (liveNow.later (Intl.DateReceiver.freshDate 0))
  exact ⟨Intl.DateReceiver.stored _ _ _,fun k =>
    current (Dates.World.mk h (fun _ => none)) 0 clock m _ k,step,step.retains⟩

def ThreeDates :=
  ∀ a b c : Reading,
    let start := frame .date false
    let u := advance false start a
    let v := advance false u b
    Dated false start a .all ∧ Dated false u b .date ∧ Dated false v c .time

theorem threeDates : ThreeDates := by
  intro a b c
  have x := dated (live .date false) a .all
  have y := dated x.persistent b .date
  exact ⟨x,y,dated y.persistent c .time⟩

def columns : List Text → Nat
  | [] => 0
  | []::xs => columns xs
  | (_::_)::xs => columns xs + 1

theorem enough (ps : List Text) : columns ps ≤ ps.flatten.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases p with
    | nil => exact ih
    | cons x xs =>
      rw [columns,List.flatten_cons,List.length_append,List.length_cons]
      exact Nat.le_trans (Nat.succ_le_succ ih)
        (by rw [Nat.succ_add];exact Nat.succ_le_succ (Nat.le_add_left _ _))

def Wide :=
  ∀ pieces : List Text, 3 ≤ columns pieces → pieces.flatten.length ≤ 9007199254740991 →
    Number.ofNat pieces.flatten.length ≠ Number.ofNat 2

theorem wide : Wide := by
  intro ps size fits same
  have lt := Nat.le_trans size (enough ps)
  have atTwo := Number.natural_injective (Nat.le_trans fits (by decide)) (by decide) same
  rw [atTwo] at lt
  exact (by decide : ¬ 3 ≤ 2) lt

end JsProof.Test262.IntlIntrinsic
