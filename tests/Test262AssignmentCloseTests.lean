import Test262AssignmentClose
import Test262Reflexivity

/-!
Synthetic controls for exception priority, getter effects, missing
methods, and the two ways the assignment can fail.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Objects.Assignment.Closing.close_iff
#print axioms JsProof.Objects.Assignment.Closing.saved
#print axioms JsProof.Objects.Assignment.Closing.failure
#print axioms JsProof.Objects.Assignment.Closing.getter_failure
#print axioms JsProof.Objects.Assignment.Closing.call_preserved

#print axioms JsProof.Objects.Assignment.Closing.invalid_return
#print axioms JsProof.Objects.Assignment.Closing.absent
#print axioms JsProof.Objects.Assignment.Closing.keep_original
#print axioms JsProof.Test262.AssignmentClose.lexAll
#print axioms JsProof.Test262.AssignmentClose.parse
#print axioms JsProof.Test262.AssignmentClose.Program.both
#print axioms JsProof.Test262.AssignmentClose.getter_increment
#print axioms JsProof.Test262.AssignmentClose.constructor_throw
#print axioms JsProof.Test262.AssignmentClose.acquire_iff
#print axioms JsProof.Test262.AssignmentClose.advance_iff
#print axioms JsProof.Test262.AssignmentClose.fault_iff
#print axioms JsProof.Test262.AssignmentClose.invoke_failure
#print axioms JsProof.Test262.AssignmentClose.cleanup_iff
#print axioms JsProof.Test262.AssignmentClose.Failed.kept
#print axioms JsProof.Test262.AssignmentClose.Failed.binding_projection
#print axioms JsProof.Test262.AssignmentClose.trial_iff
#print axioms JsProof.Test262.AssignmentClose.length_iff
#print axioms JsProof.Test262.AssignmentClose.loop_iff
#print axioms JsProof.Test262.AssignmentClose.run_iff
#print axioms JsProof.Test262.AssignmentClose.check_iff
#print axioms JsProof.Test262.AssignmentClose.Passed.unique
#print axioms JsProof.Test262.AssignmentClose.pass
#print axioms JsProof.Test262.AssignmentClose.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def setup (setter : Bool) :=
  "function MyError(){}" ++ if setter then
    "var target={set a(v){throw new MyError();}};"
  else "function thrower(){throw new MyError();}"

def test (setter : Bool) (name method : String) :=
  "var " ++ name ++ "={[Symbol.iterator](){return this;},next(){return {done:false};}," ++
  method ++ "};assert.throws(MyError,function(){" ++
  (if setter then "([target.a]=" else "var a;([a=thrower()]=") ++ name ++ ");});"

def withGetter (setter : Bool) (count : String) :=
  setup setter ++ "var returnGetterCalled=0;" ++
  test setter "iterator" "get return(){returnGetterCalled+=1;throw 'cleanup';}" ++
  "assert.sameValue(returnGetterCalled," ++ count ++ ");"

def methods (setter : Bool) (items : String) :=
  setup setter ++ "for(var returnMethod of [" ++ items ++ "]){" ++
  test setter "iterable" "return:returnMethod," ++ "}"

theorem getter_and_initializer : accepted (withGetter false "1") = true := by kernel_rfl
theorem getter_and_setter : accepted (withGetter true "1") = true := by kernel_rfl
theorem excess : accepted (withGetter true "2") = false := by kernel_rfl
theorem omitted : accepted (withGetter false "0") = false := by kernel_rfl
theorem invalid_initializer : accepted (methods false "3n,{},false") = true := by kernel_rfl
theorem invalid_setter : accepted (methods true "'method',Symbol(),2") = true := by kernel_rfl
theorem null_absent : accepted (methods false "true,null") = false := by kernel_rfl
theorem no_entries : accepted (methods true "") = false := by kernel_rfl
theorem return_break : accepted (setup false ++ "var returnGetterCalled=0;" ++
  "var iterator={[Symbol.iterator](){return\nthis;},next(){return {done:false};}," ++
  "get return(){returnGetterCalled+=1;throw 'cleanup';}};assert.throws(MyError," ++
  "function(){var a;([a=thrower()]=iterator);});assert.sameValue(returnGetterCalled,1);") = false := by
  kernel_rfl
theorem extra : accepted (methods true "'z'" ++ "throw 9;") = false := by kernel_rfl
end JsProof.Test262.AssignmentClose
