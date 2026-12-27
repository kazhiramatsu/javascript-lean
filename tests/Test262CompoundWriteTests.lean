import Test262CompoundWrite
import Test262Reflexivity

/-!
Small controls for strict write failures, short circuits and matching
the actual property, expression result and post-failure read.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundWrite
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 2000000
set_option Elab.async false
#print axioms JsProof.Test262.CompoundWrite.lexAll
#print axioms JsProof.Test262.CompoundWrite.parse
#print axioms JsProof.Test262.CompoundWrite.Program.check
#print axioms JsProof.Test262.CompoundWrite.definition
#print axioms JsProof.Test262.CompoundWrite.closed
#print axioms JsProof.Test262.CompoundWrite.getter_call
#print axioms JsProof.Test262.CompoundWrite.evaluate_iff
#print axioms JsProof.Test262.CompoundWrite.read_receiver
#print axioms JsProof.Test262.CompoundWrite.strict_failure
#print axioms JsProof.Test262.CompoundWrite.binary_or_logical
#print axioms JsProof.Test262.CompoundWrite.Reached.executed
#print axioms JsProof.Test262.CompoundWrite.Reached.run
#print axioms JsProof.Test262.CompoundWrite.after_failure
#print axioms JsProof.Test262.CompoundWrite.short
#print axioms JsProof.Test262.CompoundWrite.observed_iff
#print axioms JsProof.Test262.CompoundWrite.verify_iff
#print axioms JsProof.Test262.CompoundWrite.run_iff
#print axioms JsProof.Test262.CompoundWrite.check_iff
#print axioms JsProof.Test262.CompoundWrite.pass

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

def lock := "var obj={};Object.preventExtensions(obj);"

def descriptor (s : String) :=
  "var obj={};Object.defineProperty(obj,'prop',{" ++ s ++ ",enumerable:true,configurable:true});"

def data := descriptor "value:-1,writable:false"
def accessor := descriptor "get:function(){return 0;},set:undefined"

def attempt (s : String) := "assert.throws(TypeError,function(){obj.prop" ++ s ++ ";});"
def check (s : String) := "assert.sameValue(obj.prop," ++ s ++ ");"

theorem missing_setter : accepted (accessor ++ attempt "||=1" ++ check "0") = true := by kernel_rfl

theorem blocked_short : accepted (accessor ++ attempt "&&=1") = false := by kernel_rfl

theorem readonly_value : accepted (data ++ attempt "+=3" ++ check "-1") = true := by kernel_rfl

theorem stale : accepted (data ++ attempt "+=3" ++ check "2") = false := by kernel_rfl

theorem skipped_read : accepted (data ++ "assert.sameValue(obj.prop??=8,-1);") = true := by kernel_rfl

theorem closed_target : accepted (lock ++ attempt ">>=2") = true := by kernel_rfl

theorem side_effect : accepted (lock ++ "obj.prop&&=5;" ++ check "undefined") = true := by kernel_rfl

theorem wrong_stage : accepted (data ++ attempt "*=3n") = false := by kernel_rfl
end JsProof.Test262.CompoundWrite
