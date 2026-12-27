import Test262StringFunctionText

/-! Only typeof is observed. The trimmed contents may vary across
hosts while the checked result remains the same for every string. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringTrimCallable
open Objects
open Objects.Strings
open Values (Text)
open StringFunctionText

structure Program where
  expected : Text
  deriving Lean.ToExpr

def check (p : Program) :=
  Harness.same (.text (Assignments.ascii "string")) (.text p.expected)

def Returns (p : Program) (s : Text) :=
  ∃ output tag,
    Executes (ops s) heap (StringTrim.method.plan (.object fn) [])
      ⟨.normal (.text output),heap,[.text (.object fn) (.normal s)]⟩ ∧
    Trimming.Trims .both s output ∧ Text.Representable output ∧
    StringCreation.typeName heap (.primitive (.text output)) = some tag ∧
    Harness.same (.text tag) (.text p.expected) = true

def Verified (p : Program) :=
  StringOverride.Declared start fn prototype heap ∧ StringTrim.Loan heap heap ∧
    ∀ s : Text, Text.Representable s → Returns p s

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨allocated,StringTrim.loaned rfl,?_⟩
  intro s valid
  have output : Form.Answer StringTrim.method s (.text (Trimming.strip .both s)) :=
    Form.answer_iff.mp rfl
  exact ⟨_,_,run_iff.mp (Form.normal_iff.mpr
    ⟨rfl,s,(dispatched valid).converted,valid,output,rfl⟩),
    Trimming.strip_iff.mp rfl,Form.output output valid,rfl,ok⟩

end JsProof.Test262.StringTrimCallable
