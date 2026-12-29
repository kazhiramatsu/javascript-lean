import Test262ModuleFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace JsProof.Test262.ModuleFailure.Control
open Modules (File)

def header := "import defer * as ns from './child.js';"
def origin := "throw {code:'retry'};"
def caught (d k : String) := "try{ns." ++ k ++ "}catch(e){" ++ d ++ "=e};"
def compare := "assert.sameValue(err1,err2);"

def pairCase (k l v w : String) : List File :=
  [⟨"./app.js",header ++ "let err1,err2;" ++ caught "err1" k ++
      "assert.deepEqual(err1,{code:'" ++ v ++ "'});" ++ caught "err2" l ++ compare⟩,
   ⟨"./child.js",w⟩]

theorem first_read : check false (pairCase "absent" "other" "retry" origin) = true := by kernel_rfl
theorem then_first : check false (pairCase "then" "other" "retry" origin) = false := by kernel_rfl
theorem then_after : check false (pairCase "key" "then" "retry" origin) = false := by kernel_rfl
theorem wrong_body : check false (pairCase "a" "b" "new" origin) = false := by kernel_rfl
theorem terminated : check false (pairCase "a" "a" "retry" "throw\n{code:'retry'};") = false := by kernel_rfl
theorem later : check false (pairCase "x" "x" "retry" (origin ++ "side();")) = false := by kernel_rfl

def asyncBody (file pre after : String) : String :=
  pre ++ "asyncTest(async()=>{let err1;await import('" ++ file ++
    "').catch((e)=>{err1=e});assert.sameValue(err1.code,'retry');" ++ after ++
    "let err2;" ++ caught "err2" "absent" ++ compare ++ "});"

def early (file : String) : List File :=
  [⟨"./app.js",asyncBody file header ""⟩,⟨"./child.js",origin⟩]

def late (pre : String) : List File :=
  [⟨"./app.js",asyncBody "./child.js" "" "const{ns}=await import('./bridge.js');"⟩,
   ⟨"./bridge.js",pre ++ "export{ns};"⟩,⟨"./child.js",origin⟩]

theorem after_header : check true (early "./child.js") = true := by kernel_rfl
theorem through_bridge : check true (late header) = true := by kernel_rfl
theorem other_file : check true (early "./app.js") = false := by kernel_rfl
theorem indirect_mismatch : check true (late "import defer * as ns from './app.js';") = false := by kernel_rfl
theorem needs_defer : check true (late "import * as ns from './child.js';") = false := by kernel_rfl
theorem mode : check false (early "./child.js") = false := by kernel_rfl

end JsProof.Test262.ModuleFailure.Control

#print axioms JsProof.Test262.ModuleFailure.Read.decoded
#print axioms JsProof.Test262.ModuleFailure.prepared
#print axioms JsProof.Test262.ModuleFailure.Linked.forward
#print axioms JsProof.Test262.ModuleFailure.Jobs.caught_identity
#print axioms JsProof.Test262.ModuleFailure.Jobs.forward_identity
#print axioms JsProof.Test262.ModuleFailure.Jobs.missing_identity
#print axioms JsProof.Test262.ModuleFailure.first_step
#print axioms JsProof.Test262.ModuleFailure.ordinary
#print axioms JsProof.Test262.ModuleFailure.rethrow
#print axioms JsProof.Test262.ModuleFailure.Linked.allocation
#print axioms JsProof.Test262.ModuleFailure.Thrown.again
#print axioms JsProof.Test262.ModuleFailure.delivered
#print axioms JsProof.Test262.ModuleFailure.sound
#print axioms JsProof.Test262.ModuleFailure.Execution.unique
#print axioms JsProof.Test262.ModuleFailure.Control.first_read
#print axioms JsProof.Test262.ModuleFailure.Control.then_first
#print axioms JsProof.Test262.ModuleFailure.Control.then_after
#print axioms JsProof.Test262.ModuleFailure.Control.wrong_body
#print axioms JsProof.Test262.ModuleFailure.Control.terminated
#print axioms JsProof.Test262.ModuleFailure.Control.later
#print axioms JsProof.Test262.ModuleFailure.Control.after_header
#print axioms JsProof.Test262.ModuleFailure.Control.through_bridge
#print axioms JsProof.Test262.ModuleFailure.Control.other_file
#print axioms JsProof.Test262.ModuleFailure.Control.indirect_mismatch
#print axioms JsProof.Test262.ModuleFailure.Control.needs_defer
#print axioms JsProof.Test262.ModuleFailure.Control.mode
