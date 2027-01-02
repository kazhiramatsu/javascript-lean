import FlowClassStringCaseCall
import FlowClassStringCastFile
import Test262StringLocaleFields
import Test262StringCaseProjection

/-! Resolve each length and in-range code unit directly on its primitive.
    An absent own unit must use a separate prototype-aware operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseChecks.CasesFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain Converted conversion_iff invokePlan invoke_iff)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
variable {x y : Text} {i : Nat} {h t : World}

def measure (x y : Text) : Code Unit :=
  (.done (.number (.ofNat x.length)) : Code Datum).bind fun a =>
  (.done (.number (.ofNat y.length)) : Code Datum).bind fun b =>
  expectTrue (Harness.strict a b)

theorem measured_iff :
    Runs machine (measure x y) h () t ↔ Measured x y ∧ t = h := by
  rw [measure,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,a₀,b₀⟩
    cases a₀
    obtain ⟨_,_,a₁,ok⟩ := Runs.bind_iff.mp b₀
    cases a₁
    obtain ⟨a,b⟩ := (Confirms.test ..).run.mp ok
    exact ⟨⟨rfl,rfl,a⟩,b⟩
  rintro ⟨⟨_,_,a⟩,rfl⟩
  exact ⟨_,_,.done,.bind .done ((Confirms.test ..).run.mpr ⟨a,rfl⟩)⟩

def unitAt (s : Text) (i : Nat) : Code Nat :=
  if valid : i < s.length then .done s[i] else .blocked "absent own code unit"

theorem unit_iff {u} :
    Runs machine (unitAt x i) h u t ↔
      (Datum.text x).read (.unit false i) = (Datum.text [u]).out ∧ t = h := by
  by_cases valid : i < x.length
  · rw [unitAt,dite_eq_left valid,StringUnitLoop.indexed valid]
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    rintro ⟨eq,rfl⟩
    rw [Datum.out,Datum.out] at eq
    injection eq with d _ _
    injection d with txt
    rw [← (List.cons.inj txt).1]
    exact .done
  rw [unitAt,dite_eq_right valid,Datum.read,Values.Text.atUnit_none.mpr (Nat.le_of_not_gt valid)]
  constructor
  · intro bad; cases bad
  rintro ⟨bad,_⟩; cases bad

def two (x y : Text) (i : Nat) : Code Unit :=
  (unitAt x i).bind fun a =>
  (unitAt y i).bind fun b =>
  expectTrue (Harness.strict (.text [a]) (.text [b]))

theorem two_iff : Runs machine (two x y i) h () t ↔ Checked x y i ∧ t = h := by
  rw [two,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,left,b⟩
    obtain ⟨_,_,right,checked⟩ := Runs.bind_iff.mp b
    obtain ⟨l,rfl⟩ := unit_iff.mp left
    obtain ⟨r,rfl⟩ := unit_iff.mp right
    obtain ⟨ok,final⟩ := (Confirms.test ..).run.mp checked
    have same := of_decide_eq_true ok
    injection same with arr
    cases (List.cons.inj arr).1
    exact ⟨⟨a,l,r,ok⟩,final⟩
  rintro ⟨⟨u,l,r,ok⟩,rfl⟩
  exact ⟨u,_,unit_iff.mpr ⟨l,rfl⟩,.bind (unit_iff.mpr ⟨r,rfl⟩)
    ((Confirms.test ..).run.mpr ⟨ok,rfl⟩)⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
