import FlowClassLinearGuard
import FlowClassStringMutationText
import FlowClassRegExpGeneratorDispatch
import Test262StringTrimHook

/-! A borrowed trim operation reads String.prototype, then trim and finally call. The argument continuation only becomes reachable after all three resolutions. -/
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

open StringMutation.MutationFlow (requireObject object_iff)

def borrow : Code Unit :=
  (requireObject .prototype).bind fun i =>
  insist (decide (i = 13)) <|
  (resolve trim (.object i)).bind fun _ => resolve call trim.value

theorem prototype_iff {h v} :
    StringMutation.reference h .prototype = some (.object 13,v) ↔
    ∃ i u, Get getter h 36 (PrimitiveHome.key "String") (.object 36) 3 (.normal (.object i),u) ∧
      Get getter u i (PrimitiveHome.key "prototype") (.object i) 3 (.normal (.object 13),v) := by
  refine ⟨StringMutation.prototype_reads,?_⟩
  rintro ⟨i,u,read,get⟩
  exact Assign.bind_some_iff.mpr ⟨(.object i,u),StringMutation.read_iff.mpr read,
    StringMutation.read_iff.mpr get⟩

theorem borrow_iff {h t} : Runs machine borrow h () t ↔ Loan h t := by
  rw [borrow,Runs.bind_iff]
  constructor
  · rintro ⟨i,v,origin,rest⟩
    obtain ⟨id,checks⟩ := insisting.mp rest
    cases of_decide_eq_true id
    obtain ⟨a,b,r,s⟩ := prototype_iff.mp (object_iff.mp origin)
    obtain ⟨_,w,one,two⟩ := Runs.bind_iff.mp checks
    exact ⟨a,b,v,w,r,s,resolve_iff.mp one,resolve_iff.mp two⟩
  rintro ⟨i,u,v,w,r,s,one,two⟩
  exact ⟨13,v,object_iff.mpr (prototype_iff.mpr ⟨i,u,r,s⟩),
    insisting.mpr ⟨rfl,.bind (resolve_iff.mpr one) (resolve_iff.mpr two)⟩⟩

theorem loan_iff {h t} : loan h = some t ↔ Loan h t := by
  refine ⟨loaned,?_⟩
  rintro ⟨i,u,v,w,r,s,one,two⟩
  have hit := prototype_iff.mpr ⟨i,u,r,s⟩
  rw [loan,hit]
  exact Assign.bind_some_iff.mpr ⟨(.object 13,v),rfl,Assign.bind_some_iff.mpr
    ⟨w,RegExpActions.AdvanceFlow.located.mpr one,RegExpActions.AdvanceFlow.located.mpr two⟩⟩

end JsProof.Test262.StringTrim.TrimFlow
