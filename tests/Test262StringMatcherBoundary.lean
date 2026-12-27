import Test262StringMatcher
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatcher.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem nonmatching : accepted "Object.defineProperty(RegExp.prototype,Symbol.match,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.matchAll(/z/gi);});" = false := by kernel_rfl

theorem wrong_owner : accepted "Object.prototype[Symbol.matchAll]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){'t'.matchAll(/z/gi);});" = false := by kernel_rfl

theorem alias : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var inert='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem wrong_ref : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,inert);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem shadow : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var RegExp=/r/gm;var input='m';assert.sameValue(input.matchAll(RegExp),token);assert.sameValue(calls,1);assert.sameValue(self,RegExp);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem global : accepted "var inert={};var token={};var calls=0;var self,arguments;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;arguments=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(arguments,undefined);assert.sameValue(arguments.length,1);assert.sameValue(arguments[0],input);" = false := by kernel_rfl

theorem unobserved : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem early : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return\ntoken;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem extra : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(rx),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);void 0;" = false := by kernel_rfl

theorem foreign_arg : accepted "var inert={};var token={};var calls=0;var self,argv;RegExp.prototype[Symbol.matchAll]=function(){calls++;self=this;argv=arguments;return token;};var rx=/r/gm;var input='m';assert.sameValue(input.matchAll(inert),token);assert.sameValue(calls,1);assert.sameValue(self,rx);assert.notSameValue(argv,undefined);assert.sameValue(argv.length,1);assert.sameValue(argv[0],input);" = false := by kernel_rfl

theorem duplicate_flags : accepted "Object.defineProperty(RegExp.prototype,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.matchAll(/z/ii);});" = false := by kernel_rfl

theorem not_global : accepted "Object.defineProperty(RegExp.prototype,Symbol.matchAll,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){'t'.match(/z/gi);});" = false := by kernel_rfl

end JsProof.Test262.StringMatcher.Boundary

#print axioms JsProof.Test262.StringMatcher.Boundary.nonmatching
#print axioms JsProof.Test262.StringMatcher.Boundary.wrong_owner
#print axioms JsProof.Test262.StringMatcher.Boundary.alias
#print axioms JsProof.Test262.StringMatcher.Boundary.wrong_ref
#print axioms JsProof.Test262.StringMatcher.Boundary.shadow
#print axioms JsProof.Test262.StringMatcher.Boundary.global
#print axioms JsProof.Test262.StringMatcher.Boundary.unobserved
#print axioms JsProof.Test262.StringMatcher.Boundary.early
#print axioms JsProof.Test262.StringMatcher.Boundary.extra
#print axioms JsProof.Test262.StringMatcher.Boundary.foreign_arg
#print axioms JsProof.Test262.StringMatcher.Boundary.duplicate_flags
#print axioms JsProof.Test262.StringMatcher.Boundary.not_global
