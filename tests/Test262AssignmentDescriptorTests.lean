import Test262AssignmentDescriptor
import Test262Reflexivity

/-!
Synthetic controls for distinct identity, setter preservation, and coverage of both rows.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentDescriptor.lexAll
#print axioms JsProof.Test262.AssignmentDescriptor.parse
#print axioms JsProof.Test262.AssignmentDescriptor.Program.both
#print axioms JsProof.Test262.AssignmentDescriptor.ordinary_array_member
#print axioms JsProof.Test262.AssignmentDescriptor.snapshot_iff
#print axioms JsProof.Test262.AssignmentDescriptor.step_iff
#print axioms JsProof.Test262.AssignmentDescriptor.applied
#print axioms JsProof.Test262.AssignmentDescriptor.data_change
#print axioms JsProof.Test262.AssignmentDescriptor.setter_change
#print axioms JsProof.Test262.AssignmentDescriptor.loop_iff
#print axioms JsProof.Test262.AssignmentDescriptor.every
#print axioms JsProof.Test262.AssignmentDescriptor.Iterated.all_pairs
#print axioms JsProof.Test262.AssignmentDescriptor.compareAt_pass
#print axioms JsProof.Test262.AssignmentDescriptor.observe_iff
#print axioms JsProof.Test262.AssignmentDescriptor.run_iff
#print axioms JsProof.Test262.AssignmentDescriptor.check_iff
#print axioms JsProof.Test262.AssignmentDescriptor.Passed.unique
#print axioms JsProof.Test262.AssignmentDescriptor.pass
#print axioms JsProof.Test262.AssignmentDescriptor.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def scriptFor (setup object value : String) (different : Bool) :=
  let get := "Object.getOwnPropertyDescriptor(" ++ object ++ ",'reduce');"
  let compare := "assert.sameValue(origDesc[i],newDesc[i],'same');"
  let test := if different then
    "if(i==='value'){assert.notSameValue(origDesc[i],newDesc[i]);}else{" ++ compare ++ "}"
    else compare
  setup ++ "var origDesc=" ++ get ++ "var newDesc;" ++ object ++ ".reduce=" ++ value ++
    ";newDesc=" ++ get ++ "var descArray=[origDesc,newDesc];" ++
    "for(var j in descArray){for(var i in descArray[j]){" ++ test ++ "}}"

def setupFor (fields : String) :=
  "var tempObj={};Object.defineProperty(tempObj,'reduce',{" ++ fields ++ "});"

def setter (expected : String) :=
  scriptFor (setupFor "get:function(){return 4;},enumerable:false,set:function(){;}")
    "tempObj" "9" false ++ "assert.sameValue(tempObj.reduce," ++ expected ++ ");"

def writable (value : String) (different : Bool) :=
  scriptFor (setupFor "value:5,enumerable:false,writable:true") "tempObj" value different

theorem replace_method : accepted (scriptFor "" "Array.prototype" "function(){;}" true) = true := by kernel_rfl
theorem replace_data : accepted (writable "7" true) = true := by kernel_rfl
theorem preserve_getter : accepted (setter "4") = true := by kernel_rfl
theorem wrong_getter : accepted (setter "9") = false := by kernel_rfl
theorem check_same : accepted (writable "5" true) = false := by kernel_rfl
theorem require_change : accepted (writable "8" false) = false := by kernel_rfl
theorem suffix : accepted (setter "4" ++ "throw 1;") = false := by kernel_rfl
end JsProof.Test262.AssignmentDescriptor
