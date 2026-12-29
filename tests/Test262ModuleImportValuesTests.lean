import Test262Reflexivity
import Test262ModuleImportValues

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.ModuleImportValues.Control

def fixture (output : String) := "await true; await 'pause';" ++
  "export default await Promise.resolve(false);" ++
  "export const k = await 13; export const s = await " ++ output ++ ";" ++
  "if(false){await Promise.reject('ignored');}"

def caller (chain : Bool) (key : String) : String :=
  let assertions := "assert.sameValue(ns." ++ key ++ ",'field');assert.sameValue(ns.default,false);" ++
    "assert.sameValue(ns.k,13);"
  if chain then "import('./data.mjs').then(ns=>{" ++ assertions ++ "}).then($DONE,$DONE);"
  else "var ns=await import('./data.mjs');" ++ assertions ++ "$DONE();"

def bundle (chain : Bool) (key output : String) : List Modules.File :=
  [⟨"./use.js",caller chain key⟩,⟨"./data.mjs",fixture output⟩]

theorem direct : Pass false (bundle false "s" "'field'") := sound (by kernel_rfl)
theorem callbacks : Pass true (bundle true "s" "'field'") := sound (by kernel_rfl)
theorem wrong : check true (bundle true "s" "'earlier'") = false := by kernel_rfl
theorem missing : check false (bundle false "t" "'field'") = false := by kernel_rfl
theorem refusal : check true (bundle true "s" "Promise.reject(13)") = false := by kernel_rfl
theorem profile : check false (bundle true "s" "'field'") = false := by kernel_rfl
theorem no_then : check false [⟨"./use.js",caller false "s"⟩,
    ⟨"./data.mjs",fixture "'field'" ++ "export const then=await 0;"⟩] = false := by kernel_rfl
theorem no_side_effect : check false [⟨"./use.js",caller false "s"⟩,
    ⟨"./data.mjs",fixture "'field'" ++ "globalThis.done=1;"⟩] = false := by kernel_rfl
theorem wrong_graph : check false [
    ⟨"./use.js",caller false "s"⟩,⟨"./other.js",fixture "'field'"⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleImportValues.Control
#print axioms JsProof.Test262.ModuleImportReaction.ordered
#print axioms JsProof.Test262.ModuleImportReaction.Ready.reported
#print axioms JsProof.Test262.ModuleImportReaction.waits

#print axioms JsProof.Test262.ModuleImportValues.Read.shape_ok
#print axioms JsProof.Test262.ModuleImportValues.finished
#print axioms JsProof.Test262.ModuleImportValues.field_ok
#print axioms JsProof.Test262.ModuleImportValues.ReadsValue.unique
#print axioms JsProof.Test262.ModuleImportValues.sound
#print axioms JsProof.Test262.ModuleImportValues.Verified.all_runs
#print axioms JsProof.Test262.ModuleImportValues.Control.direct
#print axioms JsProof.Test262.ModuleImportValues.Control.callbacks
#print axioms JsProof.Test262.ModuleImportValues.Control.wrong
#print axioms JsProof.Test262.ModuleImportValues.Control.missing
#print axioms JsProof.Test262.ModuleImportValues.Control.refusal
#print axioms JsProof.Test262.ModuleImportValues.Control.profile
#print axioms JsProof.Test262.ModuleImportValues.Control.no_then
#print axioms JsProof.Test262.ModuleImportValues.Control.no_side_effect
#print axioms JsProof.Test262.ModuleImportValues.Control.wrong_graph
