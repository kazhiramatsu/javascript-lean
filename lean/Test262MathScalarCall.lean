import Test262MathScalarWord

/-!
Execute the three exact operations using the existing MathExact relation. Preserve each binary64 encoding, including both signs of zero, and compare in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathScalar
open JsProof.Values
open Compound.ArithmeticNumber (unsigned signed truncate)
open MathExact (imul)

theorem absolute_zero (h : x.finiteUnits = some (s,0)) :
    MathSpecial.resolve x (MathSpecial.route .abs (.zero s)) = some (MathSpecial.magnitude x) := by
  cases s
  · have eq : x = .posZero := MathIntegral.unique_units h rfl
    rw [eq]; rfl
  · have eq : x = .negZero := MathIntegral.unique_units h rfl
    rw [eq]; rfl

theorem region_abs (h : MathSpecial.InRegion x r) :
    MathSpecial.resolve x (MathSpecial.route .abs r) = some (MathSpecial.magnitude x) := by
  cases h with
  | nan | inner | outer | unit => rfl
  | @infinite s => cases s <;> rfl
  | zero got => exact absolute_zero got

theorem absolute (x : Number) :
    MathExact.Computes [x] (.special .abs) (MathSpecial.magnitude x) :=
  .special (MathSpecial.valid (region_abs (MathSpecial.classified x)))

theorem trunc_units (read : x.finiteUnits = some (s,n)) :
    (MathIntegral.eval .trunc x).finiteUnits =
      some (s,n / MathIntegral.scale * MathIntegral.scale) := by
  rw [MathIntegral.eval,read]
  dsimp only
  by_cases whole : n % MathIntegral.scale = 0
  · rw [ite_eq_left whole,read,Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole)]
  · rw [ite_eq_right whole]
    exact MathIntegral.signed_exact s (Nat.le_of_succ_le (MathIntegral.nearby read whole))

theorem trunc_zero (read : x.finiteUnits = some (s,n)) (below : n < MathIntegral.scale) :
    MathIntegral.eval .trunc x = Number.signed s 0 := by
  have got := trunc_units read
  rw [Nat.div_eq_of_lt below,Nat.zero_mul] at got
  exact MathIntegral.unique_units got rfl

inductive Call where
  | abs (x : Number)
  | trunc (x : Number)
  | imul (x y : Number)
  deriving Repr, Lean.ToExpr

def Call.result : Call → Number
  | .abs x => MathSpecial.magnitude x
  | .trunc x => MathIntegral.eval .trunc x
  | .imul x y => MathExact.imul x y

inductive Executes : Call → Number → Prop
  | abs (op : MathExact.Computes [x] (.special .abs) y)
      (sign : y = MathSpecial.magnitude x) : Executes (.abs x) y
  | trunc (op : MathExact.Computes [x] (.integral .trunc) y)
      (finite : ∀ s n, x.finiteUnits = some (s,n) →
        y.finiteUnits = some (s,n / MathIntegral.scale * MathIntegral.scale)) :
      Executes (.trunc x) y
  | imul (op : Product x y z) : Executes (.imul x y) z

theorem executes_iff (call : Call) : Executes call y ↔ call.result = y := by
  constructor
  · intro run
    cases run with
    | abs _ eq => exact eq.symm
    | trunc op _ =>
      cases op with
      | integral ok => exact (MathIntegral.eval_iff _ _ _).mpr ok
    | imul op => exact op.result.symm
  · rintro rfl
    cases call with
    | abs x => exact .abs (absolute x) rfl
    | trunc x =>
      exact .trunc (.integral ((MathIntegral.eval_iff _ _ _).mp rfl))
        (fun _ _ => trunc_units)
    | imul x y => exact .imul (product x y)

structure Assertion where
  call : Call
  expected : Number
  deriving Repr, Lean.ToExpr

abbrev Program := List Assertion

inductive Checked : Program → Prop
  | done : Checked []
  | step : Executes a.call y → y.sameValue a.expected = true → Checked rest → Checked (a::rest)

def check : Program → Bool
  | [] => true
  | a::rest => a.call.result.sameValue a.expected && check rest

theorem check_iff : check p = true ↔ Checked p := by
  induction p with
  | nil => exact ⟨fun _ => .done,fun _ => rfl⟩
  | cons a p ih =>
    rw [check,Bool.and_eq_true,ih]
    constructor
    · exact fun h => .step ((executes_iff _).mpr rfl) h.1 h.2
    · intro run
      cases run with
      | step op ok tail => rw [(executes_iff _).mp op]; exact ⟨ok,tail⟩

end JsProof.Test262.MathScalar
