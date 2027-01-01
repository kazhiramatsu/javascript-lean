import JPreservationNumericResult

/-!
Abstract Relational Comparison on two Numbers can return undefined.
The less-than expression maps that third outcome to false. Keep the
two operations distinct, including when one operand is NaN.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

def compared (x y : Number) := F.inequality_test_primitive_2 (primitive x) (primitive y)

noncomputable def booleanResult (v : E .t_prim) :=
  choose (α := E .t_prim) (v = F.prim_undef_0) F.false_0
    (choose (α := E .t_prim) (Branch.bit false = F.true_0 ∧ v = F.true_0) F.false_0
      (choose (α := E .t_prim) (Branch.bit false = F.true_0 ∧ v = F.false_0) F.true_0 v))

theorem false_primitive : (F.prim_bool_1 F.false_0).val = no := by
  change op {} _ [F.false_0.val] = _
  rw [Script.Global.false_bit]
  exact compute_eq r437 (single_ok Catch.no_ok) rfl

theorem undefined_primitive : F.prim_undef_0.val = undef := compute_eq (xs := []) r441 rfl rfl

theorem disabled : ¬ holds (Branch.bit false) :=
  fun h => (by decide +kernel : (no == yes) ≠ true) ((T.beq_iff no yes).mpr h)

theorem positive_bit : Branch.bit false ≠ F.true_0 := by
  intro clash
  have good : F.true_0.val = yes := compute_eq (xs := []) r996 rfl rfl
  exact disabled ((congrArg Subtype.val clash).trans good)

open Classical

theorem choose_lt (v : E .t_prim) :
    (booleanResult v).val = if v.val = undef then no else v.val := by
  classical
  have ne (w : E .t_prim) : ¬ (Branch.bit false = F.true_0 ∧ v = w) :=
    fun h => positive_bit h.1
  unfold booleanResult choose
  rw [ite_eq_right (ne _),ite_eq_right (ne _),Subtype.ext_iff,undefined_primitive]
  split <;> first | exact false_primitive | rfl

theorem comparison_raw (x y : Number) :
    (compared x y).val = ((x.lessThan y).map flag).getD undef :=
  compute_eq r298 (both_ok (clean x) (clean y)) rfl

theorem comparison_value (x y : Number) :
    (booleanResult (compared x y)).val = flag (x.lt y) := by
  rw [choose_lt,comparison_raw,Number.lt]
  cases x.lessThan y with
  | none =>
    change (if undef = undef then no else undef) = _
    rw [ite_eq_left rfl]; rfl
  | some b =>
    have ne : flag b ≠ undef := by intro eq; cases eq
    change (if flag b = undef then no else flag b) = _
    rw [ite_eq_right ne]
    cases b <;> rfl

end JsProof.JSCert.Typed.Invariant.Numeric
