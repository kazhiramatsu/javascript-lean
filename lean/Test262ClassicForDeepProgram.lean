import Test262ClassicForDeepBindings

/-!
A nine-coordinate template whose final upper bound is shared with
the third head. The checker compares the complete text including
all line breaks. Its result includes a separate proof of row count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForDeep
open ClassicFor (Execution Final)
open ClassicForLabel (Counter Span Falling scan)
open ForOf (Exit Scalar)
open JsProof.Values (Text)

/-- The final index intentionally reads the second binding. -/
def shape (wide : Bool) : List Bound :=
  [.root (if wide then 1 else 0),.ancestor 0,.ancestor 1,.ancestor 2,.ancestor 3,
    .ancestor 4,.ancestor 5,.ancestor 6,.ancestor 1]

theorem scope_ok (wide) : available 0 (shape wide) = true := by
  cases wide <;> rfl

theorem cardinality (wide : Bool) :
    (rows (shape wide) []).length = if wide then 16 else 1 := by
  cases wide <;> rfl

structure Program where
  layout : Layout
  wide : Bool
  expected : Text
  deriving Lean.ToExpr

def check (p : Program) :=
  decide (text (rows (shape p.wide) []) = p.expected)

structure Printed (p : Program) : Prop where
  effect : evaluate (shape p.wide) [] [] = appended p.expected
  execution : Nested (shape p.wide) []
  count : (rows (shape p.wide) []).length = if p.wide then 16 else 1
  dimensions : ∀ r ∈ rows (shape p.wide) [], Binary r ∧ r.length = 9
  digits : ∀ r ∈ rows (shape p.wide) [],
    line r = (r.flatMap fun x => GeneratorMeta.ascii (toString x)) ++ [10]

theorem check_iff {p} : check p = true ↔ Printed p := by
  have zero : Binary [] := fun _ h => nomatch h
  have ok := scope_ok p.wide
  have table : evaluate (shape p.wide) [] [] = appended (text (rows (shape p.wide) [])) :=
    flatten (shape p.wide) [] []
  constructor
  · intro h
    rw [check,decide_eq_true_eq] at h
    rw [h] at table
    have size : ∀ r ∈ rows (shape p.wide) [], Binary r ∧ r.length = 9 :=
      fun _ h => dimensions zero ok h
    exact ⟨table,nested zero ok,cardinality p.wide,size,fun r h => line_digits (size r h).1⟩
  · intro h
    exact decide_eq_true (congrArg Prod.snd (table.symm.trans h.effect))

end JsProof.Test262.ClassicForDeep
