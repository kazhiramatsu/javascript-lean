import Test262NumberFormat
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.NumberFormat.lexAll
#print axioms JsProof.Test262.NumberFormat.parse
#print axioms JsProof.Test262.NumberFormat.Program.both
#print axioms JsProof.Test262.NumberFormat.perform
#print axioms JsProof.Test262.NumberFormat.receiver_iff
#print axioms JsProof.Test262.NumberFormat.direct_iff
#print axioms JsProof.Test262.NumberFormat.call_iff
#print axioms JsProof.Test262.NumberFormat.alias_iff
#print axioms JsProof.Test262.NumberFormat.intrinsic
#print axioms JsProof.Test262.NumberFormat.proto_zero
#print axioms JsProof.Test262.NumberFormat.create_iff
#print axioms JsProof.Test262.NumberFormat.Created.wrapper
#print axioms JsProof.Test262.NumberFormat.Created.numeric
#print axioms JsProof.Test262.NumberFormat.eval_iff
#print axioms JsProof.Test262.NumberFormat.join_effect
#print axioms JsProof.Test262.NumberFormat.increment_iff
#print axioms JsProof.Test262.NumberFormat.zero_add_one
#print axioms JsProof.Test262.NumberFormat.one_call
#print axioms JsProof.Test262.NumberFormat.incremented
#print axioms JsProof.Test262.NumberFormat.converts_iff
#print axioms JsProof.Test262.NumberFormat.count_exact
#print axioms JsProof.Test262.NumberFormat.coerce_iff
#print axioms JsProof.Test262.NumberFormat.prepare_iff
#print axioms JsProof.Test262.NumberFormat.called_iff
#print axioms JsProof.Test262.NumberFormat.rejects_before_hook
#print axioms JsProof.Test262.NumberFormat.invoke_error
#print axioms JsProof.Test262.NumberFormat.same_data
#print axioms JsProof.Test262.NumberFormat.member_iff
#print axioms JsProof.Test262.NumberFormat.borrow_iff
#print axioms JsProof.Test262.NumberFormat.resolve_iff
#print axioms JsProof.Test262.NumberFormat.perform_iff
#print axioms JsProof.Test262.NumberFormat.matches_iff
#print axioms JsProof.Test262.NumberFormat.observed_iff
#print axioms JsProof.Test262.NumberFormat.step_iff
#print axioms JsProof.Test262.NumberFormat.startState_iff
#print axioms JsProof.Test262.NumberFormat.steps_iff
#print axioms JsProof.Test262.NumberFormat.run_iff
#print axioms JsProof.Test262.NumberFormat.check_iff
#print axioms JsProof.Test262.NumberFormat.Passed.unique
#print axioms JsProof.Test262.NumberFormat.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def same (left s : String) := "assert.sameValue(" ++ left ++ ",'" ++ s ++ "');"
def raises (err call : String) := "assert.throws(" ++ err ++ ",function(){" ++ call ++ "});"
def countHook := "var calls=0;var p={valueOf:function(){calls++;return Infinity;}};"
def failHook := "var fd={toString:function(){throw new Test262Error();}};"

theorem inherited : accepted ("class N extends Number{}var n=new N(25);" ++
    same "n.toFixed(1)" "25.0" ++ same "n.toExponential(3)" "2.500e+1") = true := by kernel_rfl
theorem not_derived : accepted ("var n=new N(25);" ++ same "n.toFixed(1)" "25.0") = false :=
  by kernel_rfl
theorem fraction : accepted (same "(-4.75).toFixed(1)" "-4.8") = true := by kernel_rfl
theorem leading_minus : accepted (same "-Infinity.toPrecision(3)" "-Infinity") = false := by kernel_rfl
theorem alias_wrong : accepted ("var toPrecision=Number.prototype.toFixed;" ++
    raises "TypeError" "toPrecision.call(null,0)") = false := by kernel_rfl
theorem alias_fault : accepted ("var toExponential=Number.prototype.toExponential;" ++
    raises "TypeError" "toExponential.call(Symbol('x'),4)") = true := by kernel_rfl
theorem count_seen : accepted (countHook ++ same "NaN.toPrecision(p)" "NaN" ++
    "assert.sameValue(calls,1);calls=0;var n=new Number(NaN);" ++
    same "n.toPrecision(p)" "NaN" ++ "assert.sameValue(calls,1);") = true := by kernel_rfl
theorem count_missing : accepted (countHook ++ same "NaN.toPrecision(p)" "NaN" ++
    "assert.sameValue(calls,0);") = false := by kernel_rfl
theorem receiver_before_count : accepted (countHook ++
    raises "TypeError" "Number.prototype.toFixed.call({},p)" ++
    "assert.sameValue(calls,0);") = true := by kernel_rfl
theorem conversion_fault : accepted (failHook ++
    raises "Test262Error" "(+Infinity).toExponential(fd)") = true := by kernel_rfl
theorem suppressed : accepted (failHook ++ same "NaN.toPrecision(fd)" "NaN") = false := by kernel_rfl
theorem no_methods : accepted (raises "TypeError"
    "Number.prototype.toFixed.call(3,{valueOf:undefined,toString:undefined})") = true := by kernel_rfl
theorem big : accepted (raises "TypeError" "(2).toExponential(1n)") = true := by kernel_rfl
theorem array_arg : accepted (same "(8).toFixed([2])" "8.00" ++
    same "(8).toFixed([])" "8") = true := by kernel_rfl
theorem rejected_arrow : accepted "assert.throws(RangeError,()/*\n*/=>(8).toPrecision(0));" = false :=
  by kernel_rfl
theorem upper_bound : accepted "assert.throws(RangeError,()=>(42).toPrecision(102));" = true :=
  by kernel_rfl
theorem new_number : accepted ("var n=new Number('3600');" ++
    same "n.toPrecision('2')" "3.6e+3") = true := by kernel_rfl
theorem catch_range : accepted ("try{s=(9).toFixed(Infinity);throw new Test262Error('bad');}" ++
    "catch(e){assert(e instanceof RangeError,'expected');}") = true := by kernel_rfl
theorem catch_wrong : accepted ("try{s=(9).toFixed(0);throw new Test262Error('bad');}" ++
    "catch(e){assert(e instanceof RangeError,'expected');}") = false := by kernel_rfl
theorem attributed : accepted ("assert.sameValue(Number.prototype.toFixed.length,1);" ++
    "assert.sameValue(Number.prototype.toFixed.hasOwnProperty('length'),true);") = true :=
  by kernel_rfl
theorem decimal_exponent : accepted (same "(1.25e-21).toExponential()" "1.25e-21") = true := by kernel_rfl
theorem large : accepted "assert.sameValue((7e21).toFixed('1.9'),String(7e21));" = true :=
  by kernel_rfl
theorem invalid_suffix : accepted (same "(1).toPrecision(1)" "1" ++ ".") = false := by kernel_rfl
theorem bad_throw : accepted ("var p={valueOf:function(){throw\nnew Test262Error();}};" ++
    raises "Test262Error" "NaN.toPrecision(p)") = false := by kernel_rfl
theorem reject_comparison : accepted (same "(25).toExponential(0)" "2e+1") = false := by kernel_rfl
end JsProof.Test262.NumberFormat
