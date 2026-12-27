import Test262ClassArray
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassArray.parse
#print axioms JsProof.Test262.ClassArray.Program.both
#print axioms JsProof.Test262.ClassArray.Program.helpers
#print axioms JsProof.Test262.ClassArray.prepared_iff
#print axioms JsProof.Test262.ClassArray.forwarded
#print axioms JsProof.Test262.ClassArray.construct_iff
#print axioms JsProof.Test262.ClassArray.create_iff
#print axioms JsProof.Test262.ClassArray.Constructed.shape
#print axioms JsProof.Test262.ClassArray.data_iff
#print axioms JsProof.Test262.ClassArray.read_iff
#print axioms JsProof.Test262.ClassArray.snapshot_iff
#print axioms JsProof.Test262.ClassArray.resized_iff
#print axioms JsProof.Test262.ClassArray.resize_iff
#print axioms JsProof.Test262.ClassArray.Resized.effect
#print axioms JsProof.Test262.ClassArray.push_iff
#print axioms JsProof.Test262.ClassArray.Pushed.extends_by_one
#print axioms JsProof.Test262.ClassArray.match_iff
#print axioms JsProof.Test262.ClassArray.compare_at_iff
#print axioms JsProof.Test262.ClassArray.compare_iff
#print axioms JsProof.Test262.ClassArray.step_iff
#print axioms JsProof.Test262.ClassArray.steps_iff
#print axioms JsProof.Test262.ClassArray.run_iff
#print axioms JsProof.Test262.ClassArray.accept_iff
#print axioms JsProof.Test262.ClassArray.passBoth

def accepted (helpers : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.accept helpers)
  | _ => false

def ordinary := "class Ar extends Array{}"
def oneArg := "class Ar extends Array{constructor(a){super(a);}}"
def pair := "class Ar extends Array{constructor(a,b){super(a,b);}}"

def prefixArray (args : String) := "var a1=new Ar(" ++ args ++ ");"
def sizeTest (expected : String) := "assert.sameValue(a1.length," ++ expected ++ ");"
def values (expected : String) := "assert.compareArray(a1,[" ++ expected ++ "]);"

def checkShape (configurable before lost : String) :=
  ordinary ++ prefixArray "'same','lost'" ++
  "var arrDesc=Object.getOwnPropertyDescriptor(a1,'length');" ++
  "assert.sameValue(arrDesc.configurable," ++ configurable ++ ");" ++
  "assert.sameValue(arrDesc.enumerable,false);assert.sameValue(arrDesc.writable,true);" ++
  "a1.length=1;assert.sameValue(a1[0],'same');assert.sameValue(a1[1]," ++ lost ++ ");" ++
  "assert.sameValue(arrDesc.value," ++ before ++ ");"

theorem length_form : accepted false (oneArg ++ prefixArray "9,4" ++ sizeTest "9") = true := by kernel_rfl
theorem length_missing : accepted false (oneArg ++ prefixArray "" ++ sizeTest "1") = true := by kernel_rfl
theorem implicit_all : accepted true (ordinary ++ prefixArray "9,4" ++ values "9,4") = true := by kernel_rfl
theorem pair_excess : accepted true (pair ++ prefixArray "9,'p',5" ++ values "9,'p'") = true := by kernel_rfl
theorem pair_missing : accepted true (pair ++ prefixArray "9" ++ values "9,undefined") = true := by kernel_rfl
theorem hidden : accepted false (checkShape "false" "2" "undefined") = true := by kernel_rfl
theorem changed_copy : accepted false (checkShape "false" "1" "undefined") = false := by kernel_rfl
theorem not_deleted : accepted false (checkShape "false" "2" "'lost'") = false := by kernel_rfl
theorem wrong_config : accepted false (checkShape "true" "2" "undefined") = false := by kernel_rfl
theorem push_value : accepted true (ordinary ++ prefixArray "2,'hi'" ++
  "a1.push(true);" ++ values "2,'hi',true" ++ sizeTest "3") = true := by kernel_rfl
theorem push_hole : accepted false (ordinary ++ prefixArray "5" ++
  "a1.push(6);assert.sameValue(a1[4],undefined);assert.sameValue(a1[5],6);" ++
  sizeTest "6") = true := by kernel_rfl
theorem push_does_not_replace : accepted true (ordinary ++ prefixArray "4,'x'" ++
  "a1.push(true);" ++ values "4,true") = false := by kernel_rfl
theorem array_empty : accepted true (ordinary ++ prefixArray "" ++ values "") = true := by kernel_rfl
theorem signed : accepted true (ordinary ++ prefixArray "NaN,-0" ++ values "NaN,0") = false := by kernel_rfl
theorem same_nan : accepted true (ordinary ++ prefixArray "NaN,-0" ++ values "NaN,-0") = true := by kernel_rfl
theorem wrong_arity : accepted false (ordinary ++ prefixArray "3" ++ sizeTest "1") = false := by kernel_rfl
theorem no_helper : accepted false (ordinary ++ prefixArray "" ++ values "") = false := by kernel_rfl
theorem extra_helper : accepted true (ordinary ++ prefixArray "" ++ sizeTest "0") = false := by kernel_rfl
theorem missing_call : accepted false ("class Ar extends Array{constructor(a){}}" ++
  prefixArray "5" ++ sizeTest "5") = false := by kernel_rfl
theorem suffix : accepted false (ordinary ++ prefixArray "6" ++ sizeTest "6" ++ "a1.push();") =
  false := by kernel_rfl
end JsProof.Test262.ClassArray
