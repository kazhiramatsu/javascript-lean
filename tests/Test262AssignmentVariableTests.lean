import Test262AssignmentVariable
import Test262Reflexivity

/-!
Small controls for Script instantiation, evaluation and observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentVariable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.AssignmentVariable.lexAll
#print axioms JsProof.Test262.AssignmentVariable.parse
#print axioms JsProof.Test262.AssignmentVariable.Program.both
#print axioms JsProof.Test262.AssignmentVariable.previously
#print axioms JsProof.Test262.AssignmentVariable.hoisted
#print axioms JsProof.Test262.AssignmentVariable.prepare_iff
#print axioms JsProof.Test262.AssignmentVariable.link_iff
#print axioms JsProof.Test262.AssignmentVariable.chain_iff
#print axioms JsProof.Test262.AssignmentVariable.eval_iff
#print axioms JsProof.Test262.AssignmentVariable.Chain.source
#print axioms JsProof.Test262.AssignmentVariable.Chain.literal
#print axioms JsProof.Test262.AssignmentVariable.result_iff
#print axioms JsProof.Test262.AssignmentVariable.execute_iff
#print axioms JsProof.Test262.AssignmentVariable.step_iff
#print axioms JsProof.Test262.AssignmentVariable.steps_iff
#print axioms JsProof.Test262.AssignmentVariable.unresolvable
#print axioms JsProof.Test262.AssignmentVariable.missing_read
#print axioms JsProof.Test262.AssignmentVariable.missing_receiver
#print axioms JsProof.Test262.AssignmentVariable.missing_rhs
#print axioms JsProof.Test262.AssignmentVariable.Fault.failure
#print axioms JsProof.Test262.AssignmentVariable.fault_iff
#print axioms JsProof.Test262.AssignmentVariable.run_iff
#print axioms JsProof.Test262.AssignmentVariable.check_iff
#print axioms JsProof.Test262.AssignmentVariable.Passed.unique
#print axioms JsProof.Test262.AssignmentVariable.pass
#print axioms JsProof.Test262.AssignmentVariable.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem hoist : accepted
    "v=3;var v;var v;assert.sameValue(v,3);" = true := by kernel_rfl

theorem pending : accepted
    "assert.sameValue(v,undefined);var v=4;assert.sameValue(v,4);" = true := by kernel_rfl

theorem nested : accepted
    "var a;var b;assert.sameValue((a=b=12),12);assert.sameValue(a,b);" = true := by kernel_rfl

theorem right_first : accepted
    "var q={};var x;var a=q;assert.sameValue(q.x=(x=8),8);assert.sameValue(a['x'],x);" = true := by
  kernel_rfl

theorem same_receiver : accepted
    "var a={};var b=a;a.x=(a={});assert.sameValue(b.x,a);" = true := by kernel_rfl

theorem changed_receiver : accepted
    "var a={};var b=a;a.x=(a={});assert.sameValue(a.x,a);" = false := by kernel_rfl

theorem index : accepted
    "var a={1:'yes',b:4};a['1']=7;assert.sameValue(a[1],7);a.b=3;assert.sameValue(a['b'],3);" =
      true := by kernel_rfl

theorem cover : accepted
    "var v;(v)=true;assert.sameValue(v,true);" = true := by kernel_rfl

theorem breaks : accepted
    "var a;a\n=\n5;if(a!==5){throw new Test262Error('misread');}" = true := by kernel_rfl

theorem script_await : accepted "var await=4;await=9;" = true := by kernel_rfl

theorem return_assignment :
    accepted "var p=0;if((p=9)!==9){throw new Test262Error('bad'+((p=9)));}" = true := by
  kernel_rfl

theorem allocation : accepted ("var a=new Object();var b=new Object();a.p=2.7;b.p=a.p;" ++
    "if(b.p!==a.p){throw new Test262Error('missing'+(b.p));}" ++
    "else{if(a===b){throw new Test262Error('alias');}}") = true := by kernel_rfl

theorem stale : accepted "var p=0;p=8;if(p!==0){throw new Test262Error('bad');}" = false := by
  kernel_rfl

theorem missing_member : accepted
    "assert.throws(ReferenceError,function(){__missing99__.x=9;});" = true := by kernel_rfl

theorem known_member : accepted
    "assert.throws(ReferenceError,function(){Number.x=9;});" = false := by kernel_rfl

def missing (y : String) := "try{missingA=" ++ y ++
  ";throw new Test262Error('assignment completed'+(missingA=" ++ y ++
  "));}catch(e){if((e instanceof ReferenceError)!==true){throw new Test262Error('wrong'+(e));}}"

theorem rhs_error : accepted (missing "missingB") = true := by kernel_rfl
theorem self_error : accepted (missing "missingA") = true := by kernel_rfl
theorem declaration_conflict : accepted (missing "eval") = false := by kernel_rfl
theorem no_implicit_strict : accepted "fresh=9;" = false := by kernel_rfl
theorem bad_target : accepted "var x=2;(x=9)=4;" = false := by kernel_rfl
theorem hidden_effect : accepted "var x=1;assert.sameValue(x,1);throw 1;" = false := by kernel_rfl
theorem no_proto : accepted "var x={};x['__proto__']=9;" = false := by kernel_rfl
end JsProof.Test262.AssignmentVariable
