import Test262Super
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SuperScripts.Controls

private def checked (p : Profile) (source : String) : Option Bool :=
  match lexAll p source with
  | .ok ts => match parse p ts with
    | some ss => some (check p ss)
    | none => none
  | .error _ => none

theorem argument_first : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...unresolvableReference,...iter);}}assert.throws(ReferenceError,function(){new Test262ChildClass();});"# = some true := by kernel_rfl

theorem argument_first_wrong : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...unresolvableReference,...iter);}}assert.throws(TypeError,function(){new Test262ChildClass();});"# = some false := by kernel_rfl

theorem lookup_first : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[3],...iter,...unresolvableReference);}}assert.throws(TypeError,function(){new Test262ChildClass();});"# = some true := by kernel_rfl

theorem lookup_first_wrong : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[3],...iter,...unresolvableReference);}}assert.throws(ReferenceError,function(){new Test262ChildClass();});"# = some false := by kernel_rfl

theorem generator_first : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...function*(){throw new Test262Error();}(),...iter);}}assert.throws(Test262Error,function(){new Test262ChildClass();});"# = some true := by kernel_rfl

theorem generator_first_wrong : checked .items r#"var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...function*(){throw new Test262Error();}(),...iter);}}assert.throws(TypeError,function(){new Test262ChildClass();});"# = some false := by kernel_rfl

theorem object_error : checked .items r#"class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super({a:1,...unresolvableReference});}}assert.throws(ReferenceError,function(){new Test262ChildClass();});"# = some true := by kernel_rfl

theorem object_error_wrong : checked .items r#"class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super({a:1,...unresolvableReference});}}assert.throws(TypeError,function(){new Test262ChildClass();});"# = some false := by kernel_rfl

theorem capture_error : checked .items r#"var iter={};iter[Symbol.iterator]=function(){return {get next(){throw new Test262Error();}};};class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],...iter);}}assert.throws(Test262Error,function(){new Test262ChildClass();});"# = some true := by kernel_rfl

theorem capture_error_wrong : checked .items r#"var iter={};iter[Symbol.iterator]=function(){return {get next(){throw new Test262Error();}};};class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],...iter);}}assert.throws(TypeError,function(){new Test262ChildClass();});"# = some false := by kernel_rfl

theorem items : checked .items r#"var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem items_wrong : checked .items r#"var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments[2],4);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem assignment : checked .items r#"var source=[8,7];var target;var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(target,source);assert.sameValue(arguments[0],8);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...target=source);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem assignment_wrong : checked .items r#"var source=[8,7];var target;var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments[0],7);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...target=source);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem positions : checked .items r#"var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,0);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[]);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem positions_wrong : checked .items r#"var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,1);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[]);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem counter : checked .items r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=1;return {next:function(){nextCount+=1;return {done:nextCount===4,value:nextCount};}};};var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],2);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...iter,...iter);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem counter_wrong : checked .items r#"var iter={};iter[Symbol.iterator]=function(){var nextCount=1;return {next:function(){nextCount+=1;return {done:nextCount===4,value:nextCount};}};};var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments[2],4);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...iter,...iter);}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem record : checked (.record .plain) r#"let o={a:9};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,9);assert(Object.is(obj.b,o));callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,b:o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem record_wrong : checked (.record .plain) r#"let o={a:9};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,2);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,b:o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem readback : checked (.record .plain) r#"var getterCallCount=0;var o={get a(){return ++getterCallCount;}};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,2);assert.sameValue(getterCallCount,2);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,...o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem readback_wrong : checked (.record .plain) r#"var getterCallCount=0;var o={get a(){return ++getterCallCount;}};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,1);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,...o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem helper : checked (.record .properties) r#"var callCount=0;class Test262ParentClass{constructor(obj){verifyProperty(obj,"a",{value:7,enumerable:true,configurable:true,writable:true});assert.sameValue(obj.a,undefined);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...null,a:7});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem helper_wrong : checked (.record .properties) r#"var callCount=0;class Test262ParentClass{constructor(obj){verifyProperty(obj,"a",{value:7,enumerable:true,configurable:true,writable:true});assert.sameValue(obj.a,7);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...null,a:7});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem order : checked (.record .compare) r#"var calls=[];var o={get y(){calls.push(1)},get x(){calls.push(2)}};var callCount=0;class Test262ParentClass{constructor(obj){assert.compareArray(calls,[1,2]);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem order_wrong : checked (.record .compare) r#"var calls=[];var o={get y(){calls.push(1)},get x(){calls.push(2)}};var callCount=0;class Test262ParentClass{constructor(obj){assert.compareArray(calls,[2,1]);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o});}}new Test262ChildClass();assert.sameValue(callCount,1);"# = some false := by kernel_rfl

end JsProof.Test262.SuperScripts.Controls

#print axioms JsProof.Test262.SuperScripts.Controls.argument_first
#print axioms JsProof.Test262.SuperScripts.Controls.argument_first_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.lookup_first
#print axioms JsProof.Test262.SuperScripts.Controls.lookup_first_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.generator_first
#print axioms JsProof.Test262.SuperScripts.Controls.generator_first_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.object_error
#print axioms JsProof.Test262.SuperScripts.Controls.object_error_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.capture_error
#print axioms JsProof.Test262.SuperScripts.Controls.capture_error_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.items
#print axioms JsProof.Test262.SuperScripts.Controls.items_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.assignment
#print axioms JsProof.Test262.SuperScripts.Controls.assignment_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.positions
#print axioms JsProof.Test262.SuperScripts.Controls.positions_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.counter
#print axioms JsProof.Test262.SuperScripts.Controls.counter_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.record
#print axioms JsProof.Test262.SuperScripts.Controls.record_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.readback
#print axioms JsProof.Test262.SuperScripts.Controls.readback_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.helper
#print axioms JsProof.Test262.SuperScripts.Controls.helper_wrong
#print axioms JsProof.Test262.SuperScripts.Controls.order
#print axioms JsProof.Test262.SuperScripts.Controls.order_wrong
