import Test262SuperCalls
import Test262Reflexivity

/-!
Synthetic construction bodies and negative controls. No official source
text is embedded. The engine comparison is a separate CI task.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.SuperCalls.parse
#print axioms JsProof.Test262.SuperCalls.Program.both
#print axioms JsProof.Test262.SuperCalls.parseInt_binding
#print axioms JsProof.Test262.SuperCalls.executes_iff
#print axioms JsProof.Test262.SuperCalls.already_bound
#print axioms JsProof.Test262.SuperCalls.success
#print axioms JsProof.Test262.SuperCalls.target_forwarded
#print axioms JsProof.Test262.SuperCalls.constructed_iff
#print axioms JsProof.Test262.SuperCalls.same_observations
#print axioms JsProof.Test262.SuperCalls.observed_iff
#print axioms JsProof.Test262.SuperCalls.custom_return
#print axioms JsProof.Test262.SuperCalls.start_iff
#print axioms JsProof.Test262.SuperCalls.ended_iff
#print axioms JsProof.Test262.SuperCalls.failed_iff
#print axioms JsProof.Test262.SuperCalls.duplicate_effects
#print axioms JsProof.Test262.SuperCalls.arg_throws
#print axioms JsProof.Test262.SuperCalls.parent_throws
#print axioms JsProof.Test262.SuperCalls.before_validation
#print axioms JsProof.Test262.SuperCalls.outer_arguments
#print axioms JsProof.Test262.SuperCalls.checks_iff
#print axioms JsProof.Test262.SuperCalls.forward_iff
#print axioms JsProof.Test262.SuperCalls.captured
#print axioms JsProof.Test262.SuperCalls.foreign_set
#print axioms JsProof.Test262.SuperCalls.foreign_selected
#print axioms JsProof.Test262.SuperCalls.foreign_constructed
#print axioms JsProof.Test262.SuperCalls.foreign_iff
#print axioms JsProof.Test262.SuperCalls.foreign_only
#print axioms JsProof.Test262.SuperCalls.run_iff
#print axioms JsProof.Test262.SuperCalls.check_iff
#print axioms JsProof.Test262.SuperCalls.Passed.unique
#print axioms JsProof.Test262.SuperCalls.pass
#print axioms JsProof.Test262.SuperCalls.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def replaced (separator : String) :=
  "var customThisValue={};var value;function Parent(){return" ++ separator ++ "customThisValue;}" ++
  "class Child extends Parent{constructor(){value=super();}}new Child();" ++
  "assert.sameValue(value,customThisValue,'chosen');"

def twiceCheck (name : String) :=
  "var caught;function Parent(){}class Child extends Parent{constructor(){super();" ++
  "try{super();}catch(err){caught=err;}}}new Child();assert.sameValue(typeof caught,'object');" ++
  "assert.sameValue(caught.constructor," ++ name ++ ",'duplicate');"

def nonctor (ctor : String) :=
  "var evaluatedArg=false;var caught;class C extends Object{constructor(){" ++
  "try{super(evaluatedArg=true);}catch(err){caught=err;}}}Object.setPrototypeOf(C," ++ ctor ++ ");" ++
  "try{new C();}catch(_){}assert.sameValue(typeof caught,'object');" ++
  "assert.sameValue(caught.constructor,TypeError);assert(evaluatedArg);"

def invoked (length last : String) :=
  "var expectedNewTarget=function(){};var thisValue,instance,args,actualNewTarget;" ++
  "function Parent(){thisValue=this;args=arguments;actualNewTarget=new.target;}" ++
  "class Child extends Parent{constructor(){super(4,1,2);}}" ++
  "instance=Reflect.construct(Child,[9,8,7],expectedNewTarget);assert.sameValue(thisValue,instance);" ++
  "assert.sameValue(args.length," ++ length ++ ");assert.sameValue(args[0],4);" ++
  "assert.sameValue(args[1],1);assert.sameValue(args[2]," ++ last ++ ");" ++
  "assert.sameValue(actualNewTarget,expectedNewTarget);"

def other (realm : String) :=
  "var other=$262.createRealm().global;var C=new other.Function();C.prototype=null;" ++
  "class B extends function(){}{constructor(){super();}}var b=Reflect.construct(B,[],C);" ++
  "assert.sameValue(Object.getPrototypeOf(b)," ++ realm ++ "Object.prototype,'realm');"

theorem normal_custom : accepted (replaced " ") = true := by kernel_rfl
theorem asi_return : accepted (replaced "/*\n*/") = false := by kernel_rfl
theorem bound_value : Program.both (.replace .bound) = true := by kernel_rfl
theorem duplicate_bind : accepted (twiceCheck "ReferenceError") = true := by kernel_rfl
theorem wrong_error : accepted (twiceCheck "TypeError") = false := by kernel_rfl
theorem argument : Program.both (.failed .argument .identity) = true := by kernel_rfl
theorem construct : Program.both (.failed .construction .identity) = true := by kernel_rfl
theorem arg_effect : accepted (nonctor "parseInt") = true := by kernel_rfl
theorem constructor : accepted (nonctor "Object") = false := by kernel_rfl
theorem call : accepted (invoked "3" "2") = true := by kernel_rfl
theorem outer_value : accepted (invoked "3" "7") = false := by kernel_rfl
theorem wrong_length : accepted (invoked "4" "2") = false := by kernel_rfl
theorem selected : accepted (other "other.") = true := by kernel_rfl
theorem mixed_realms : accepted (other "") = false := by kernel_rfl
end JsProof.Test262.SuperCalls
