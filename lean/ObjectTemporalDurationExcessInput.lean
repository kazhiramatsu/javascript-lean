import ObjectTemporalDurationExcessBound

/-!
Round the signed integer literal to binary64 before creating the one-field duration. Doubling every valid duration at or above half the boundary fails during addition.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationExcess
open Values (Number Text)
open Values (Number Text)
open DurationTime (fixed sum Sum total balance largest)
open BinaryDuration (result SlotResult)
open Resolution (field Captured save Saved)
open Rounding (orient)
variable {a b c d : Duration} {sub : Bool}

inductive Scale where
  | days | seconds | milli | micro | nano
  deriving Lean.ToExpr, DecidableEq

def Scale.slot : Scale → Int → Duration
  | .days,n => {days := n}
  | .seconds,n => {seconds := n}
  | .milli,n => {milliseconds := n}
  | .micro,n => {microseconds := n}
  | .nano,n => {nanoseconds := n}

structure Term where
  scale : Scale
  coefficient : Int
  deriving Lean.ToExpr

def Term.convert (x : Term) : Option Duration := do
  let n ← field x.coefficient
  let d := x.scale.slot n
  guard (save d = some d)
  return d

structure Operand (x : Term) (d : Duration) : Prop where
  rounded : ∃ n, Captured x.coefficient n ∧
    (Number.ofInt x.coefficient).finiteUnits =
      some (decide (x.coefficient < 0),n.natAbs * 2^1074) ∧ d = x.scale.slot n
  saved : Saved d d

variable {x : Term}

theorem operand (h : x.convert = some d) : Operand x d := by
  unfold Term.convert at h
  obtain ⟨n,c,h⟩ := Exact.next h
  dsimp only at h
  obtain ⟨_,g,h⟩ := Exact.next h
  cases h
  have cap := Resolution.captured c
  refine ⟨⟨_,cap,SubsecondShift.signedUnits cap,rfl⟩,Resolution.saved ?_⟩
  simp only [guard] at g
  split at g
  · assumption
  · cases g

theorem Operand.unique (u : Operand x a) (v : Operand x b) : a = b := by
  obtain ⟨_,first,_,rfl⟩ := u.rounded
  obtain ⟨_,second,_,rfl⟩ := v.rounded
  rw [first.unique second]

theorem Operand.fixed (u : Operand x a) : DurationTime.fixed a = true := by
  obtain ⟨_,_,_,rfl⟩ := u.rounded
  cases x.scale <;> rfl

def near (x : Term) : Option Duration := do
  let d ← x.convert
  guard (d.normalized.natAbs * 2 ≥ limit)
  return d

theorem double (h : near x = some a) :
    Operand x a ∧ Cause a false a .addition := by
  unfold near at h
  obtain ⟨d,h₁,h⟩ := Exact.next h
  obtain ⟨_,g,h⟩ := Exact.next h
  cases h
  have hi : a.normalized.natAbs * 2 ≥ limit := by
    simp only [guard] at g
    split at g
    · assumption
    · cases g
  refine ⟨operand h₁,.addition ?_⟩
  change limit ≤ (a.normalized + a.normalized).natAbs
  have twice (m : Int) : m + m = m * 2 := by
    change m + m = m * (1 + 1)
    rw [Int.mul_add,Int.mul_one]
  rw [twice,Int.natAbs_mul]
  exact hi

end JsProof.Objects.Temporal.DurationExcess
