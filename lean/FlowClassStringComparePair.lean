import FlowClassStringCompareIndex

/-! Compare just the specified projection of the two strings.
    This does not entail agreement at any unobserved index. -/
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

abbrev Pair := StringCaseProjection.Program

def start (localize : Bool) := if localize then StringLocale.initial else StringCaseLegacy.initial

def pair (mode : Bool) (p : Pair) : Code Unit :=
  (invokePlan mode p.call).bind fun s =>
  (chain s p.expected).bind fun _ =>
  (indexed s p.index).bind fun u =>
  (indexed p.expected p.index).bind fun v =>
    expectTrue (Harness.strict u v)

def PairTrace (mode : Bool) (p : Pair) :=
  ∃ final, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (pair mode p) (start mode))
    (Flow.VM.start (.done ()) final)

theorem pair_iff {mode} {p : Pair} :
    PairTrace mode p ↔
    ∃ x h a b c d u t v z, StringCaseLegacy.CaseFlow.Called mode (start mode) p.call x h ∧
      Measured x p.expected ∧ Missing h x "index" a ∧ Missing a p.expected "index" b ∧
      Missing b x "input" c ∧ Missing c p.expected "input" d ∧
      StringIndexRead.Read d x p.index u t ∧ StringIndexRead.Read t p.expected p.index v z ∧
      Harness.strict u v = true := by
  constructor
  · rintro ⟨last,run⟩
    rw [Flow.VM.execution_iff,pair,Runs.bind_iff] at run
    obtain ⟨s,w,call,rest⟩ := run
    obtain ⟨_,d,checked,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨size,a,b,c,l,m,n,o⟩ := chain_iff.mp checked
    obtain ⟨u,t,first,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨v,z,second,ok⟩ := Runs.bind_iff.mp rest
    exact ⟨s,w,a,b,c,d,u,t,v,z,invoke_iff.mp call,size,l,m,n,o,indexed_iff.mp first,
      indexed_iff.mp second,((Confirms.test ..).run.mp ok).1⟩
  rintro ⟨s,w,a,b,c,d,u,t,v,z,call,size,l,m,n,o,first,second,ok⟩
  exact ⟨z,Flow.VM.execution_iff.mpr (.bind (invoke_iff.mpr call)
    (.bind (chain_iff.mpr ⟨size,a,b,c,l,m,n,o⟩) (.bind (indexed_iff.mpr first)
      (.bind (indexed_iff.mpr second) ((Confirms.test ..).run.mpr ⟨ok,rfl⟩)))))⟩

theorem plain_pair {p} : PairTrace false p ↔ StringCaseProjection.Verified p :=
  ⟨fun ran => ⟨StringGuard.listed _,pair_iff.mp ran⟩,fun valid => pair_iff.mpr valid.2⟩

theorem locale_pair {p} : PairTrace true p ↔ StringLocaleFields.Indexed p :=
  ⟨fun ran => ⟨StringLocale.listed _,pair_iff.mp ran⟩,fun valid => pair_iff.mpr valid.2⟩

end JsProof.Test262.StringCaseChecks.CasesFlow
