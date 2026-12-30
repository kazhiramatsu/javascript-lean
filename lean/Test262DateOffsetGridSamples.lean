import ObjectDateVisitLoop

/-! Timestamp generation follows the helper update order. The new
increment is selected before advancing the timestamp, so the first
gap is 98 hours. The initial three exceptional values are seconds. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.DateOffsetGrid
open Objects Dates
open Dates.OffsetQuery (zero millis Visit)
open Dates.VisitLoop (Action Exact Total Loop)

def maximum := 2145859200
def hour := 60 * 60
def day := 24 * hour
def expansion := 30 * day
def center := 1268553600
def startTime := center - 67 * day
def stopTime := center + 67 * day
def shortGap := 83 * hour
def longGap := 98 * hour
def nextGap (i : Nat) := if i = shortGap then longGap else shortGap

def walk : Nat → Nat → Nat → Option (List Nat)
  | 0,_,_ => none
  | n+1,t,inc =>
    if t < stopTime then
      (walk n (t + nextGap inc) (nextGap inc)).map (t :: ·)
    else some []

inductive Built : Nat → Nat → List Nat → Prop where
  | done : stopTime ≤ t → Built t inc []
  | step : t < stopTime → t < t + nextGap inc → t + nextGap inc ≤ maximum →
    Built (t + nextGap inc) (nextGap inc) xs → Built t inc (t::xs)

theorem gap (inc : Nat) : 0 < nextGap inc ∧ nextGap inc ≤ longGap := by
  unfold nextGap
  split <;> decide

theorem built (ok : walk fuel t inc = some xs) : Built t inc xs := by
  induction fuel generalizing t inc xs with
  | zero => cases ok
  | succ fuel ih =>
    rw [walk] at ok
    split at ok
    next advance =>
      cases more : walk fuel (t + nextGap inc) (nextGap inc) with
      | none => rw [more] at ok;cases ok
      | some tail =>
        rw [more] at ok
        cases ok
        exact .step advance (Nat.lt_add_of_pos_right (gap inc).1)
          (Nat.le_trans (Nat.add_le_add (Nat.le_of_lt advance) (gap inc).2)
            (by decide : stopTime + longGap ≤ maximum)) (ih more)
    next stop =>
      cases ok
      exact .done (Nat.le_of_not_lt stop)

def scan := walk 37 startTime (nextGap longGap)
def generated := scan.getD []
def special := [0,expansion,maximum]
def seconds := special ++ generated
def timestamps := seconds.map (· * 1000)
def size := timestamps.length

theorem sequence :
    startTime + 67 * day = center ∧ nextGap longGap = shortGap ∧
    nextGap shortGap = longGap ∧ scan = some generated ∧
    Built startTime (nextGap longGap) generated ∧ size = 39 :=
  ⟨rfl,rfl,rfl,rfl,built (fuel:=37) rfl,rfl⟩

def Bounded (cap : Nat) (xs : List Nat) := ∀ x ∈ xs, x ≤ cap

theorem Built.bounded (proof : Built t inc xs) : Bounded maximum xs := by
  induction proof with
  | done => intro _ member;cases member
  | step _ grows bound _ ih =>
    intro x member
    cases member with
    | head => exact Nat.le_trans (Nat.le_of_lt grows) bound
    | tail _ inRest => exact ih x inRest

theorem all_seconds : Bounded maximum seconds := by
  intro x member
  cases member with
  | head => exact Nat.zero_le _
  | tail _ rest =>
    cases rest with
    | head => exact (by decide : expansion ≤ maximum)
    | tail _ rest =>
      cases rest with
      | head => exact Nat.le_refl _
      | tail _ rest => exact sequence.2.2.2.2.1.bounded _ rest

def largest := maximum * 1000

theorem scaled {xs : List Nat} (ok : Bounded maximum xs) :
    Bounded largest (xs.map (· * 1000)) := by
  induction xs with
  | nil => intro _ mem;cases mem
  | cons x xs ih =>
    intro t mem
    cases mem with
    | head => exact Nat.mul_le_mul_right _ (ok x (.head _))
    | tail _ rest => exact ih (fun y h => ok y (.tail _ h)) t rest

theorem all_timestamps : Bounded largest timestamps := scaled all_seconds

theorem limits : maximum ≤ largest ∧ largest ≤ TimeClip.edge ∧
    largest + maximum ≤ 9007199254740991 ∧ maximum / 2 * 2 = maximum := by decide

end JsProof.Test262.DateOffsetGrid
