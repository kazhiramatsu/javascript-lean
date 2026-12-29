import Test262MathAngleArray
import Test262MathNaNValues

/-!
The checked x and y operand order is independent from assignment order. Each of the three loop iterations checks SameValue of a computed result, with numeric spelling only for a concatenating note.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathAngle
open JsProof.Values JsProof.Objects
open MathNaN (array Put Own)


structure Program where
  varyingY : Bool
  fixed : Number
  a : Number
  b : Number
  c : Number
  expected : Number
  concat : Bool
  deriving Repr, Lean.ToExpr

def Program.x (p : Program) (n : Number) := if p.varyingY then p.fixed else n
def Program.y (p : Program) (n : Number) := if p.varyingY then n else p.fixed
def Program.contents (p : Program) := [p.a,p.b,p.c]

def valid (p : Program) (n : Number) :=
  decide (MathExact.angle (p.y n) (p.x n) = some p.expected) && (!p.concat || MathNaN.short n)

def Check (p : Program) (n : Number) :=
  Evaluated (p.y n) (p.x n) p.expected ∧ (p.concat = true → MathNaN.Printable n)

theorem valid_iff : valid p n = true ↔ Check p n := by
  rw [valid,Check,Bool.and_eq_true,decide_eq_true_eq,evaluated_iff]
  apply and_congr Iff.rfl
  cases p.concat
  · exact ⟨fun _ bad => (by cases bad),fun _ => rfl⟩
  · exact ⟨fun hit _ => MathNaN.short_iff.mp hit,fun h => MathNaN.short_iff.mpr (h rfl)⟩

def approved (p : Program) := valid p p.a && valid p p.b && valid p p.c

structure Runs (p : Program) : Prop where
  build : Built p.varyingY p.a p.b p.c
  traversed : Walk (store p.varyingY p.a p.b p.c) 0 p.contents 3
  first : Check p p.a
  second : Check p p.b
  third : Check p p.c

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,valid_iff,valid_iff,valid_iff]
  exact ⟨fun q => ⟨built _ _ _ _,indexed _ _ _ _,q.1.1,q.1.2,q.2⟩,
    fun q => ⟨⟨q.first,q.second⟩,q.third⟩⟩

theorem Runs.all (q : Runs p) (hit : n ∈ p.contents) : Check p n := by
  cases hit with
  | head => exact q.first
  | tail _ m =>
    cases m with
    | head => exact q.second
    | tail _ m =>
      cases m with
      | head => exact q.third
      | tail _ none => cases none

end JsProof.Test262.MathAngle
