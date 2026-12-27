import Test262ClassPrivateBase
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateBase
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateBase.parse
#print axioms JsProof.Test262.ClassPrivateBase.Program.both
#print axioms JsProof.Test262.ClassPrivateBase.dichotomy
#print axioms JsProof.Test262.ClassPrivateBase.wrong_brand
#print axioms JsProof.Test262.ClassPrivateBase.nullish
#print axioms JsProof.Test262.ClassPrivateBase.boxed
#print axioms JsProof.Test262.ClassPrivateBase.primitive
#print axioms JsProof.Test262.ClassPrivateBase.failure_iff
#print axioms JsProof.Test262.ClassPrivateBase.initialize_iff
#print axioms JsProof.Test262.ClassPrivateBase.activate_iff
#print axioms JsProof.Test262.ClassPrivateBase.Active.separate
#print axioms JsProof.Test262.ClassPrivateBase.inc_iff
#print axioms JsProof.Test262.ClassPrivateBase.Increments.exact
#print axioms JsProof.Test262.ClassPrivateBase.instance_iff
#print axioms JsProof.Test262.ClassPrivateBase.Caught.instanceof
#print axioms JsProof.Test262.ClassPrivateBase.raise_iff
#print axioms JsProof.Test262.ClassPrivateBase.Raised.kept
#print axioms JsProof.Test262.ClassPrivateBase.step_iff
#print axioms JsProof.Test262.ClassPrivateBase.Step.counted
#print axioms JsProof.Test262.ClassPrivateBase.Step.untouched
#print axioms JsProof.Test262.ClassPrivateBase.runAll_iff
#print axioms JsProof.Test262.ClassPrivateBase.Runs.counted
#print axioms JsProof.Test262.ClassPrivateBase.run_iff
#print axioms JsProof.Test262.ClassPrivateBase.Passed.finalCount
#print axioms JsProof.Test262.ClassPrivateBase.check_iff
#print axioms JsProof.Test262.ClassPrivateBase.Passed.unique
#print axioms JsProof.Test262.ClassPrivateBase.pass
#print axioms JsProof.Test262.ClassPrivateBase.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def header (parameter field space : String) :=
  "let count=9;class C{#p=42;method(" ++ parameter ++
  "){count++;try{count++;this." ++ field ++
  ";}catch(e){count++;if(e instanceof TypeError){throw" ++ space ++ "new Test262Error();}}}}"

def attempt (err argument count : String) :=
  "assert.throws(" ++ err ++ ",()=>{new C().method.call(" ++ argument ++
  ");});assert.sameValue(count," ++ count ++ ");"

def readCase := header "" "#p" " "
def writeCase := header "v" "#p=v" " "
def part := attempt "Test262Error"

theorem boxed_symbol : accepted (readCase ++ part "Symbol('token')" "12") = true := by kernel_rfl
theorem boxed_numeric : accepted (writeCase ++ part "7n,8" "12" ++
    part "6,1" "15") = true := by kernel_rfl
theorem boxed_text : accepted (writeCase ++ part "'x',3" "12") = true := by kernel_rfl
theorem nullish_get : accepted (readCase ++ part "undefined" "12") = true := by kernel_rfl
theorem nullish_put : accepted (writeCase ++ part "null,1" "12") = true := by kernel_rfl
theorem no_slot : accepted (header "" "# p" " " ++ part "7" "12") = false := by kernel_rfl
theorem no_asi : accepted (header "" "#p" "\n" ++ part "7" "12") = false := by kernel_rfl
theorem count_reset : accepted (readCase ++ part "9" "12" ++ part "5" "12") = false := by kernel_rfl
theorem failed_write : accepted (writeCase ++ part "5" "12") = false := by kernel_rfl
theorem failed_get : accepted (readCase ++ part "5,4" "12") = false := by kernel_rfl
theorem wrong_type : accepted (readCase ++ attempt "TypeError" "7" "12") = false := by kernel_rfl
theorem empty : accepted writeCase = false := by kernel_rfl
theorem overflow : inc (2^53) = none := by kernel_rfl
end JsProof.Test262.ClassPrivateBase
