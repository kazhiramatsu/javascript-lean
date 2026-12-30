import Test262IntlMathRangeRun

/-!
Whole source and both strictness variants. The Result projection is parametric over rendering and plural data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlMathRange
open Values Objects


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
/-- Verify each row in a separate kernel reduction. The list index ties
all deductions back to the exact sequence parsed from this source. -/
inductive Checked (m : Intl.MathRange.Method) : List Row → Prop where
  | nil : Checked m []
  | cons : check m r = true → Checked m rs → Checked m (r::rs)

theorem Checked.all {m xs} (h : Checked m xs) : xs.all (check m) = true := by
  induction h with
  | nil => rfl
  | cons head _ tail => rw [List.all_cons,head,tail];rfl

theorem assembled {p : Program} (populated : p.rows.isEmpty = false)
    (rows : Checked p.method p.rows) : verify p = true := by
  rw [verify,populated,rows.all]; rfl

end JsProof.Test262.IntlMathRange
