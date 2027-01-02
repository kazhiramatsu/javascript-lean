import FlowClassStringCallbackMethods

/-! Apply the ordinary protocol and the functional replacement loop. An
    arbitrary callback plan supplies actual effects for each matching position. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCallback.CallFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open Values (Text)
open Strings.Replacement (Mode)
variable {h t : World}
variable {port : Port} {body : Callback}

def invokePlan (fn : ObjectId) (port : Port) (body : Callback) (m : Mode) (s q : Text) : Code Trace :=
  if Strings.allowed s && StringEdition.supported (.text q) then
    Flow.CallReplacement.dispatch .es2025 (methods fn port) (ops fn body)
      (request fn m s q)
  else .blocked "unsupported input"

theorem restored {fn m s q out} :
    run fn body m s q h = some out ↔ Evaluated fn body m s q h out := by
  refine ⟨evaluated,?_⟩
  intro ok
  have supported : StringEdition.supported (.text q) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok.normalInput.2.1,ok.normalInput.2.2⟩
  rw [run,ite_eq_left (Bool.and_eq_true_iff.mpr
    ⟨Strings.allowed_iff.mpr ok.normalInput.1,supported⟩)]
  exact Strings.Replacement.dispatch_iff.mpr ok.dispatch

theorem invoke_iff (ok : Implements port body) {fn m s q out} :
    Runs machine (invokePlan fn port body m s q) h out t ↔
      run fn body m s q h = some out ∧ out.heap = t := by
  rw [invokePlan,run]
  cases Strings.allowed s && StringEdition.supported (.text q)
  · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  exact Flow.CallReplacement.dispatch_exact (models ok fn)

theorem evaluated_iff (ok : Implements port body) {fn m s q out} :
    Runs machine (invokePlan fn port body m s q) h out t ↔
      Evaluated fn body m s q h out ∧ out.heap = t := by
  rw [invoke_iff ok,restored]

end JsProof.Test262.StringCallback.CallFlow
