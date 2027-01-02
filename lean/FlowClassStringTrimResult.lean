import FlowClassStringTrimMode

/-! The exact method result governs both representability and the assertion. The checker can replay a relational observation without re-running either property read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrim.TrimFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)

variable {ops : Ops State} {h t : World} {i fn : ObjectId} {s expected : Text}

theorem first_trim (first : First ops h i fn s t) :
    Trimmed ops h (.object i) expected t ↔
      Text.Representable s ∧ Harness.same (.text (Trimming.strip .both s)) (.text expected) = true := by
  constructor
  · rintro ⟨_,r,x,read,valid,_,stripped,same⟩
    cases first_text first read
    cases Trimming.strip_iff.mpr stripped
    exact ⟨valid,same⟩
  rintro ⟨valid,same⟩
  obtain ⟨a,b,no,hit,func,body⟩ := first
  have ready : Dispatched ops h i fn s t := ⟨a,b,no,hit,func,body,valid⟩
  exact ready.trimmed same

theorem dispatch_iff :
    dispatch ops h i fn = some (s,t) ↔ First ops h i fn s t ∧ Text.Representable s := by
  constructor
  · intro hit
    obtain ⟨a,b,no,found,active,body,valid⟩ := dispatched hit
    exact ⟨⟨a,b,no,found,active,body⟩,valid⟩
  rintro ⟨⟨a,b,no,found,active,body⟩,valid⟩
  refine Assign.bind_some_iff.mpr ⟨(.normal .undef,a),no,?_⟩
  dsimp only
  rw [guard,ite_eq_left rfl]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr
    ⟨(.normal (.object fn),b),found,?_⟩⟩
  dsimp only
  rw [guard,ite_eq_left rfl]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,?_⟩
  rw [guard,ite_eq_left active]
  refine Assign.bind_some_iff.mpr ⟨(),rfl,Assign.bind_some_iff.mpr
    ⟨(.normal (.primitive (.text s)),t),body,?_⟩⟩
  dsimp only
  rw [guard,ite_eq_left (allowed_iff.mpr valid)]
  rfl

end JsProof.Test262.StringTrim.TrimFlow
