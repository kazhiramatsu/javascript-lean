import Test262UriWriteTable

/-!
Iterations on the entire admitted table. The counter changes once per outer iteration. With a surrogate table it advances after the comparisons and otherwise before the sole comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriWrite
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape)
open UriEncode (Spelled cont trail two three four)
open UriBits (Extract extract)
open UriSurrogates (Make make_one make_two encoder indexed array)
open UriLiteral (Call)
open UriOctets (Val num op Exact Formatted format left right)
open NumericSpaces (Steps)

open UriOctets (Bump)
open Arrays (maxLength)

structure Program where
  mode : Mode
  plan : Plan
  deriving Repr,DecidableEq,Lean.ToExpr

theorem size_limit (k : Plan) : k.size ≤ 65536 := by cases k <;> simp only [Plan.size] <;> decide
theorem stop_limit (k : Plan) : k.stop ≤ 2^53 := by cases k <;> simp only [Plan.stop,Plan.start,Plan.size] <;> decide

theorem admissible_length (ok : admissible first xs = true) :
    0 < xs.length ∧ xs.length ≤ maxLength := by
  rw [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  cases xs with
  | nil => exact False.elim (ok.1.1 rfl)
  | cons _ _ => exact ⟨Nat.succ_pos _,ok.1.2⟩

theorem width_limit (ok : valid k = true) : 0 < k.width ∧ k.width ≤ maxLength := by
  cases k with
  | highs xs => exact admissible_length (first:=0xDC00) ok
  | lows xs => exact admissible_length (first:=0xD800) ok
  | _ => decide

theorem call_range (ok : valid k = true) : 0 < k.calls ∧ k.calls ≤ 2^53 := by
  have w := width_limit ok
  have s : 0 < k.size := by cases k <;> simp only [Plan.size] <;> decide
  exact ⟨Nat.mul_pos s w.1,Nat.le_trans (Nat.mul_le_mul (size_limit k) w.2) (by decide)⟩

def Plan.countFirst : Plan → Bool
  | .highs _ | .lows _ => false
  | _ => true

/-- The status starts true. Only a failed comparison would set it
false. Every comparison on this path has an equality proof. -/
def Checked (p : Program) (i : Nat) := Steps (Cell p.mode p.plan i) p.plan.width 0

inductive Outer (p : Program) (i : Nat) : Prop where
  | incrementFirst (plain : p.plan.countFirst = true)
      (counter : Bump (i-p.plan.start)) (body : Checked p i)
  | incrementLast (nested : p.plan.countFirst = false)
      (body : Checked p i) (counter : Bump (i-p.plan.start))

theorem Outer.checked (run : Outer p i) : Checked p i := by cases run <;> assumption

theorem loop (ok : valid p.plan = true) :
    Steps (Outer p) p.plan.stop p.plan.start := by
  refine Steps.complete (Outer p) p.plan.start p.plan.size (stop_limit p.plan) ?_
  intro i lo hi
  have w := Nat.le_trans (width_limit ok).2 (by decide : maxLength ≤ 2^53)
  have body : Checked p i :=
    UriUnits.steps w (fun _ inside => cell p.mode ok lo hi inside)
  have atIndex : i-p.plan.start < p.plan.size := by
    have eq : p.plan.start + (i-p.plan.start) < p.plan.start+p.plan.size := by
      rw [Nat.add_sub_of_le lo];exact hi
    exact Nat.lt_of_add_lt_add_left eq
  have bump := (UriOctets.increments (Nat.le_trans (size_limit p.plan) (by decide))).bounds.2
    _ (Nat.zero_le _) atIndex
  cases early : p.plan.countFirst with
  | true => exact .incrementFirst early bump body
  | false => exact .incrementLast early body bump

def approved (p : Program) := valid p.plan

structure Runs (p : Program) : Prop where
  admitted : valid p.plan = true
  calls : 0 < p.plan.calls ∧ p.plan.calls ≤ 2^53
  counters : UriOctets.Counted p.plan.size
  rows : Steps (Outer p) p.plan.stop p.plan.start

theorem approved_iff : approved p = true ↔ Runs p :=
  ⟨fun h => ⟨h,call_range h,
    UriOctets.increments (Nat.le_trans (size_limit p.plan) (by decide)),loop h⟩,fun ok => ok.admitted⟩

theorem Runs.every (ok : Runs p) (lo : p.plan.start ≤ i) (hi : i < p.plan.stop)
    (inside : j < p.plan.width) : Cell p.mode p.plan i j :=
  ((ok.rows.bounds.2 i lo hi).checked.bounds.2 j (Nat.zero_le _) inside)

end JsProof.Test262.UriWrite
