import FlowClassStringTrimLoan
import FlowClassStringLink

/-! A single string plan computes the trimmed value and records the conversion. The expected text is used only after a normal result. -/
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

variable {m : Flow.StringPlan.Methods State} {ops : Ops State}

def matchText (m : Flow.StringPlan.Methods State) (ops : Ops State) (x : V)
    (expected : Text) : Code Unit :=
  (Flow.StringPlan.compile m ops (method.plan x [])).bind fun a =>
  match a.result with
  | .normal (.text s) => expectTrue (Harness.same (.text s) (.text expected))
  | _ => .blocked "trim did not produce a string"

theorem examine_iff {h x expected t} :
    examine ops h x expected = some t ↔ Trimmed ops h x expected t := by
  refine ⟨examined,?_⟩
  rintro ⟨_,s,result,_,_,ran,_,same⟩
  rw [examine,Strings.run_iff.mpr ran]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [guard,ite_eq_left same]
  rfl

theorem match_iff (ok : Flow.StringPlan.Models m ops) {h x expected t} :
    Runs machine (matchText m ops x expected) h () t ↔ Trimmed ops h x expected t := by
  rw [matchText,Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,u,es⟩,w,computed,last⟩
    obtain ⟨ran,rfl⟩ := (Flow.StringPlan.run_iff ok).mp computed
    cases out with
    | normal v =>
      cases v <;> try cases last
      obtain ⟨same,eq⟩ := (Confirms.test ..).run.mp last
      cases eq
      apply examine_iff.mp
      rw [examine,Strings.run_iff.mpr ran]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [guard,ite_eq_left same]
      rfl
    | _ => cases last
  rintro ⟨_,s,result,_,_,ran,_,same⟩
  exact ⟨_,_,(Flow.StringPlan.run_iff ok).mpr ⟨ran,rfl⟩,(Confirms.test ..).run.mpr ⟨same,rfl⟩⟩

def compare (x : V) (expected : Text) := matchText StringCalls.CallFlow.engine StringCalls.ops x expected

theorem compare_iff {h x expected t} :
    Runs machine (compare x expected) h () t ↔ Trimmed StringCalls.ops h x expected t :=
  match_iff StringCalls.CallFlow.models

end JsProof.Test262.StringTrim.TrimFlow
