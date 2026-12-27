import Test262ClassBoxed
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassBoxed.parse
#print axioms JsProof.Test262.ClassBoxed.Program.both
#print axioms JsProof.Test262.ClassBoxed.Program.helpers
#print axioms JsProof.Test262.ClassBoxed.prepared_iff
#print axioms JsProof.Test262.ClassBoxed.symbol_distinction
#print axioms JsProof.Test262.ClassBoxed.Prepared.target
#print axioms JsProof.Test262.ClassBoxed.allocate_iff
#print axioms JsProof.Test262.ClassBoxed.construct_iff
#print axioms JsProof.Test262.ClassBoxed.create_iff
#print axioms JsProof.Test262.ClassBoxed.boxed
#print axioms JsProof.Test262.ClassBoxed.data_iff
#print axioms JsProof.Test262.ClassBoxed.converted
#print axioms JsProof.Test262.ClassBoxed.trim_iff
#print axioms JsProof.Test262.ClassBoxed.valueOf_iff
#print axioms JsProof.Test262.ClassBoxed.observe_iff
#print axioms JsProof.Test262.ClassBoxed.length_iff
#print axioms JsProof.Test262.ClassBoxed.bound_iff
#print axioms JsProof.Test262.ClassBoxed.step_iff
#print axioms JsProof.Test262.ClassBoxed.steps_iff
#print axioms JsProof.Test262.ClassBoxed.run_iff
#print axioms JsProof.Test262.ClassBoxed.accept_iff
#print axioms JsProof.Test262.ClassBoxed.passBoth

def accepted (helpers : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.accept helpers)
  | _ => false

def bool (input : String) := "class Bln extends Boolean{}var b2=new Bln(" ++ input ++ ");"
def text (input : String) := "class S extends String{}var s2=new S(" ++ input ++ ");"
def lengthTest (value writable : String) :=
  "verifyProperty(s2,'length',{value:" ++ value ++ ",writable:" ++ writable ++
  ",enumerable:false,configurable:false,});"
def proto := "class Obj extends Object{}var obj=new Obj(10);"

theorem symbol_ok : accepted false "class Obj extends Symbol{}" = true := by kernel_rfl
theorem symbol_new : accepted false ("class S extends Symbol{}var s=new S();" ++
  "assert.notSameValue(s,'v');") = false := by kernel_rfl
theorem boolean_true : accepted false (bool "'z'" ++
  "assert.notSameValue(b2,true);assert.sameValue(b2.valueOf(),true);") = true := by kernel_rfl
theorem boolean_empty : accepted false (bool "" ++
  "assert.sameValue(b2.valueOf(),false);") = true := by kernel_rfl
theorem boolean_zero : accepted false (bool "0" ++
  "assert.sameValue(b2.valueOf(),false);") = true := by kernel_rfl
theorem number_neg_zero : convert [.primitive (.number ((Number.ofNat 0).negate))]
    .boolean = some (.boxed (flag false)) := by kernel_rfl
theorem number_nan : convert [.primitive (.number .nan)]
    .boolean = some (.boxed (flag false)) := by kernel_rfl
theorem boolean_empty_text : accepted false (bool "''" ++
  "assert.sameValue(b2.valueOf(),true);") = false := by kernel_rfl
theorem boolean_box : accepted false (bool "3" ++
  "assert.sameValue(b2,true);") = false := by kernel_rfl
theorem string_trim : accepted false (text "'  foo bar  '" ++
  "assert.sameValue(s2.trim(),'foo bar');") = true := by kernel_rfl
theorem string_trim_keep : accepted false (text "' A B '" ++
  "assert.sameValue(s2.trim(),'AB');") = false := by kernel_rfl
theorem string_extract : accepted false (text "'  x '" ++
  "assert.sameValue(s2.valueOf(),'  x ');") = true := by kernel_rfl
theorem trim_other : accepted false (bool "'  q '" ++
  "assert.sameValue(b2.trim(),'q');") = false := by kernel_rfl
theorem no_binding : accepted false (text "'q'" ++
  "assert.notSameValue(s1,'q');") = false := by kernel_rfl
theorem derived : accepted false (proto ++
  "assert.notSameValue(Object.getPrototypeOf(obj),Object.prototype);") = true := by kernel_rfl
theorem not_parent : accepted false (proto ++
  "assert.sameValue(Object.getPrototypeOf(obj),Object.prototype);") = false := by kernel_rfl
theorem string_length : accepted true (text "'qq'" ++ lengthTest "2" "false" ++
  lengthTest "2" "false") = true := by kernel_rfl
theorem empty_length : accepted true (text "" ++ lengthTest "0" "false") = true := by kernel_rfl
theorem not_length : accepted true (text "'q'" ++ lengthTest "2" "false") = false := by kernel_rfl
theorem readonly : accepted true (text "'q'" ++ lengthTest "1" "true") = false := by kernel_rfl
theorem helper_required : accepted false (text "'q'" ++ lengthTest "1" "false") = false := by kernel_rfl
theorem helper_absent : accepted true (text "'q'" ++
  "assert.sameValue(s2.trim(),'q');") = false := by kernel_rfl
theorem reject_extra : accepted false (text "'q'" ++
  "assert.sameValue(s2.trim(),'q');s2.x=true;") = false := by kernel_rfl
end JsProof.Test262.ClassBoxed
