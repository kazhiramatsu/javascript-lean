import Test262Reflexivity
import Test262ModuleClient

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.ModuleClient.Control

def one (text : String) : List Modules.File := [⟨"./test.mjs",text⟩]
def missing (sep : String) :=
  "assert.throws(Test262Error,function(){asyncTest(function(){throw" ++ sep ++
  "new Error('unused');});});"
def decl (sep msg : String) :=
  "async function note(){return" ++ sep ++ "'a';}" ++
  "var AsyncFunction=(async function(){}).constructor;" ++
  "assert.sameValue(note instanceof AsyncFunction,true);" ++
  "note().then(v=>{assert.sameValue('" ++ msg ++ "',v);});"
def first := "try{}catch({a=await 7}){}"
def second := "try{}catch({b:item=await 3}){}"
def third := "try{}catch([v=await 0]){}"

theorem empty : Pass .helper (one "asyncTest(async function(){});") := sound (by kernel_rfl)
theorem no_callback : Pass .noDone (one (missing " ")) := sound (by kernel_rfl)
theorem body : Pass .declaration (one (decl " " "a")) := sound (by kernel_rfl)
theorem bindings : Pass .guarded (one (first ++ second ++ third)) := sound (by kernel_rfl)
theorem swapped : check .helper (one (missing " ")) = false := by kernel_rfl
theorem invalid_throw : check .noDone (one (missing "\n")) = false := by kernel_rfl
theorem moved : check .declaration (one (decl "\n" "a")) = false := by kernel_rfl
theorem result : check .declaration (one (decl " " "b")) = false := by kernel_rfl
theorem abrupt : check .guarded (one "try{throw 3;}catch([v=await 1]){}") = false := by kernel_rfl
theorem bad_binding : check .guarded (one "try{}catch([await=await 1]){}") = false :=
  by kernel_rfl
theorem wrong_module : check .guarded ((one first) ++ one second) = false := by kernel_rfl
theorem trailing : check .guarded (one (third ++ "throw 0;")) = false := by kernel_rfl

end JsProof.Test262.ModuleClient.Control

#print axioms JsProof.Test262.ModuleClient.Helper.bypass
#print axioms JsProof.Test262.ModuleClient.Helper.promise
#print axioms JsProof.Test262.ModuleClient.Helper.success
#print axioms JsProof.Test262.ModuleClient.Helper.rejected
#print axioms JsProof.Test262.ModuleClient.Helper.caught
#print axioms JsProof.Test262.ModuleClient.skipped
#print axioms JsProof.Test262.ModuleClient.untouched
#print axioms JsProof.Test262.ModuleClient.Decl.brand
#print axioms JsProof.Test262.ModuleClient.Decl.observed
#print axioms JsProof.Test262.ModuleClient.observed
#print axioms JsProof.Test262.ModuleClient.sound
#print axioms JsProof.Test262.ModuleClient.Control.empty
#print axioms JsProof.Test262.ModuleClient.Control.no_callback
#print axioms JsProof.Test262.ModuleClient.Control.body
#print axioms JsProof.Test262.ModuleClient.Control.bindings
#print axioms JsProof.Test262.ModuleClient.Control.swapped
#print axioms JsProof.Test262.ModuleClient.Control.invalid_throw
#print axioms JsProof.Test262.ModuleClient.Control.moved
#print axioms JsProof.Test262.ModuleClient.Control.result
#print axioms JsProof.Test262.ModuleClient.Control.abrupt
#print axioms JsProof.Test262.ModuleClient.Control.bad_binding
#print axioms JsProof.Test262.ModuleClient.Control.wrong_module
#print axioms JsProof.Test262.ModuleClient.Control.trailing
