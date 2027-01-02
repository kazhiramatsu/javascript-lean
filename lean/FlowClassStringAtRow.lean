import FlowClassStringAtArgument

/-! Perform each method lookup before evaluating its argument. The compiled call returns its own conversion history and final heap, consumed by the assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringAtPrimitive.AtFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringFunctionText (start fn heap)
open StringCalls.LoopFlow (fixed obtainMethod obtained)
open CallableNumeric (Marked)

def apply (source s : Text) : Option StringAtPrimitive.Value → Code (Strings.Trace State)
  | none => callable source s
  | some x => plain s x

def rowPlan (source s : Text) (q : Test) : Code Unit :=
  (obtainMethod method (string s)).bind fun _ =>
  (apply source s q.argument).bind fun tr =>
    expectTrue (decide (tr.result = .normal q.expected))

theorem reaches {source s q t} :
    Runs machine (rowPlan source s q) start () t ↔
      ∃ tr, Runs machine (apply source s q.argument) start tr t ∧ tr.result = .normal q.expected := by
  have read := obtained.mpr (callee s)
  rw [rowPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,h,head,rest⟩
    cases (fixed read head).2
    obtain ⟨tr,u,ran,seen⟩ := Runs.bind_iff.mp rest
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp seen
    exact ⟨tr,ran,of_decide_eq_true same⟩
  rintro ⟨tr,ran,same⟩
  exact ⟨_,_,read,.bind ran ((Confirms.test ..).run.mpr ⟨decide_eq_true same,rfl⟩)⟩

theorem row_iff {source s q} (valid : Strings.allowed s = true) (mark : Marked source) :
    (∃ t, Runs machine (rowPlan source s q) start () t) ↔ Test.check s q = true := by
  rcases q with ⟨arg,d⟩
  cases arg with
  | none =>
    constructor
    · rintro ⟨t,ran⟩
      obtain ⟨tr,did,hit⟩ := reaches.mp ran
      have output := (callable_iff valid mark).mp did
      cases output.1
      exact decide_eq_true (Objects.Completion.normal.inj hit)
    intro ok
    exact ⟨_,reaches.mpr ⟨_,callable_ran valid mark,congrArg Objects.Completion.normal
      (of_decide_eq_true ok)⟩⟩
  | some x =>
    dsimp only [Test.check]
    constructor
    · rintro ⟨t,ran⟩
      obtain ⟨tr,did,hit⟩ := reaches.mp ran
      rw [(plain_iff.mp did).1]
      exact decide_eq_true hit
    intro ok
    cases result : run s x with
    | none => rw [result] at ok; cases ok
    | some tr =>
      rw [result] at ok
      exact ⟨_,reaches.mpr ⟨_,plain_iff.mpr ⟨result,rfl⟩,of_decide_eq_true ok⟩⟩

end JsProof.Test262.StringAtPrimitive.AtFlow
