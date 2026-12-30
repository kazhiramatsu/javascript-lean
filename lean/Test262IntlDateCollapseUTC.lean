import Test262IntlDateCollapseRead
import ObjectDateRead
import ObjectAssignPlan

/-!
Use the seven-argument constructor and ToLocalTime projectors on a Gregorian UTC host. Reject accidental carries, clipping, the constructor year adjustment and unequal whole-second fields. Require an exact component round trip.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateCollapse
open Values Objects


open Dates (Parts Epoch Input)
open Intl.DateCollapse (atSecond)

def whole (a b : Parts) := decide
  (a.year = b.year ∧ a.month = b.month ∧ a.day = b.day ∧ a.hour = b.hour ∧
    a.minute = b.minute ∧ a.second = b.second)

theorem whole_sound {a b} (same : whole a b = true) : atSecond a = atSecond b := by
  obtain ⟨y,m,d,h,min,sec⟩ := of_decide_eq_true same
  unfold atSecond
  rw [y,m,d,h,min,sec]

def stamp (v : Parts) : Option Int := do
  let .finite n ← (Input.fields v).eval | none
  let actual ← Dates.decompose n
  guard (whole v actual && decide (v.ms = actual.ms))
  return n

structure Made (v : Parts) (n : Int) : Prop where
  allocated : Dates.Construct (.fields v) (.finite n)
  valid : (Epoch.finite n).Valid
  localTime : Dates.decompose n = some v
  roundTrip : ∃ c : Temporal.Rounding.Civil, c.date.dateTime c.time = true ∧
    c.epoch = n*1000000 ∧ c.time.microsecond = 0 ∧ c.time.nanosecond = 0 ∧
    v = Parts.ofCivil c

theorem made {v n} (h : stamp v = some n) : Made v n := by
  cases build : (Input.fields v).eval with
  | none => rw [stamp,build] at h;cases h
  | some epoch =>
    cases epoch with
    | invalid => rw [stamp,build] at h;cases h
    | finite x =>
      rw [stamp,build] at h
      change (do let actual ← Dates.decompose x
                 guard (whole v actual && decide (v.ms = actual.ms))
                 return x) = some n at h
      obtain ⟨actual,localTime,ok⟩ := Assign.bind_some_iff.mp h
      cases valid : (whole v actual && decide (v.ms = actual.ms)) with
      | false => rw [valid] at ok;cases ok
      | true =>
        rw [valid] at ok
        cases ok
        obtain ⟨sec,ms⟩ := Bool.and_eq_true_iff.mp valid
        have same : v = actual := by
          obtain ⟨y,m,d,h,min,s⟩ := of_decide_eq_true sec
          cases v; cases actual
          dsimp only at y m d h min s
          have last := of_decide_eq_true ms
          dsimp only at last
          rw [y,m,d,h,min,s,last]
        subst actual
        obtain ⟨c,live⟩ := Dates.construct build
        exact ⟨c,live,localTime,Dates.decomposed localTime⟩

def verify (p : Program) :=
  (stamp p.repeated).isSome && (stamp p.left).isSome && (stamp p.right).isSome &&
    whole p.left p.right

theorem found {v} (h : (stamp v).isSome = true) : ∃ n, Made v n := by
  cases s : stamp v with
  | none => rw [s] at h;cases h
  | some n => exact ⟨n,made s⟩

end JsProof.Test262.IntlDateCollapse
