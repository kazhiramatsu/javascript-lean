import Test262Super
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SuperScripts.Boundary

private def parsed (p : Profile) (source : String) : Bool :=
  match lexAll p source with
  | .ok ts => (parse p ts).isSome
  | .error _ => false

private def accepted (source : String) : Bool :=
  parsed .items source || parsed (.record .plain) source

theorem invalid_parent : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends other{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem same_name : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ParentClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem parent_return : accepted "var callCount=0;class Test262ParentClass{constructor(){return {};assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unknown_child : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Other();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem no_new : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem nonempty_child_args : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass(3);assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unexpected_field : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{field = 4;constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem super_twice : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super();super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem before_binding : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){this.a=1;super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem no_super : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){f(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem after_call : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);return {};}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem missing_marker : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(1,2,3,4);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem wrong_token : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(.. .[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem assignment_setup : accepted "var source=[8,7];var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(target,source);assert.sameValue(arguments[0],8);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...target=source);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unknown_mode : accepted "var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...unresolvableReference,...other);}}assert.throws(ReferenceError,function(){new Test262ChildClass();});" = false := by kernel_rfl

theorem aliased_marker : accepted "var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...function++(){throw new Test262Error();}(),...iter);}}assert.throws(Test262Error,function(){new Test262ChildClass();});" = false := by kernel_rfl

theorem aliased_increment : accepted "var getterCallCount=0;var o={get a(){return *getterCallCount;}};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,2);assert.sameValue(getterCallCount,2);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,...o});}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem wrong_formal : accepted "let o={a:9};var callCount=0;class Test262ParentClass{constructor(args){assert.sameValue(obj.a,9);assert(Object.is(obj.b,o));callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({...o,b:o});}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem false_harness : accepted "var iter={};iter[Symbol.iterator]=function(){ return null; };class Test262ParentClass{constructor(){}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[3],...iter,...unresolvableReference);}}assert.throws(SyntaxError,function(){new Test262ChildClass();});" = false := by kernel_rfl

theorem parent_extras : accepted "class Test262ParentClass{constructor(){throw new Test262Error();}}class Test262ChildClass extends Test262ParentClass{constructor(){super({a:1,...unresolvableReference});}}assert.throws(ReferenceError,function(){new Test262ChildClass();});" = false := by kernel_rfl

theorem guarded_statement : accepted "var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);bad();" = false := by kernel_rfl

theorem named_parameter : accepted "var callCount=0;class Test262ParentClass{constructor(arguments){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],3);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...[1,2],3,...[4]);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem return_asi : accepted "var iter={};iter[Symbol.iterator]=function(){var nextCount=1;return {next:function(){nextCount+=1;return\n{done:nextCount===4,value:nextCount};}};};var callCount=0;class Test262ParentClass{constructor(){assert.sameValue(arguments.length,4);assert.sameValue(arguments[2],2);callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super(...iter,...iter);}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem nonliteral_record : accepted "let o={a:9};var callCount=0;class Test262ParentClass{constructor(obj){assert.sameValue(obj.a,9);assert(Object.is(obj.b,o));callCount+=1;}}class Test262ChildClass extends Test262ParentClass{constructor(){super({a:9,b:o});}}new Test262ChildClass();assert.sameValue(callCount,1);" = false := by kernel_rfl

end JsProof.Test262.SuperScripts.Boundary

#print axioms JsProof.Test262.SuperScripts.Boundary.invalid_parent
#print axioms JsProof.Test262.SuperScripts.Boundary.same_name
#print axioms JsProof.Test262.SuperScripts.Boundary.parent_return
#print axioms JsProof.Test262.SuperScripts.Boundary.unknown_child
#print axioms JsProof.Test262.SuperScripts.Boundary.no_new
#print axioms JsProof.Test262.SuperScripts.Boundary.nonempty_child_args
#print axioms JsProof.Test262.SuperScripts.Boundary.unexpected_field
#print axioms JsProof.Test262.SuperScripts.Boundary.super_twice
#print axioms JsProof.Test262.SuperScripts.Boundary.before_binding
#print axioms JsProof.Test262.SuperScripts.Boundary.no_super
#print axioms JsProof.Test262.SuperScripts.Boundary.after_call
#print axioms JsProof.Test262.SuperScripts.Boundary.missing_marker
#print axioms JsProof.Test262.SuperScripts.Boundary.wrong_token
#print axioms JsProof.Test262.SuperScripts.Boundary.assignment_setup
#print axioms JsProof.Test262.SuperScripts.Boundary.unknown_mode
#print axioms JsProof.Test262.SuperScripts.Boundary.aliased_marker
#print axioms JsProof.Test262.SuperScripts.Boundary.aliased_increment
#print axioms JsProof.Test262.SuperScripts.Boundary.wrong_formal
#print axioms JsProof.Test262.SuperScripts.Boundary.false_harness
#print axioms JsProof.Test262.SuperScripts.Boundary.parent_extras
#print axioms JsProof.Test262.SuperScripts.Boundary.guarded_statement
#print axioms JsProof.Test262.SuperScripts.Boundary.named_parameter
#print axioms JsProof.Test262.SuperScripts.Boundary.return_asi
#print axioms JsProof.Test262.SuperScripts.Boundary.nonliteral_record
