import Test262ParameterScopeFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ParameterScope.Program.check
#print axioms JsProof.Test262.ParameterScope.Program.run
#print axioms JsProof.Test262.ParameterScope.Program.Success
#print axioms JsProof.Test262.ParameterScope.Pass
#print axioms JsProof.Test262.ParameterScope.parse
#print axioms JsProof.Test262.ParameterScope.lexAll
#print axioms JsProof.Test262.ParameterScope.Store.resolve
#print axioms JsProof.Test262.ParameterScope.Store.read
#print axioms JsProof.Test262.ParameterScope.Closure.invoke
#print axioms JsProof.Test262.ParameterScope.Resolves
#print axioms JsProof.Test262.ParameterScope.Evaluated
#print axioms JsProof.Test262.ParameterScope.Prepared
#print axioms JsProof.Test262.ParameterScope.Dispatch
#print axioms JsProof.Test262.ParameterScope.Executed
#print axioms JsProof.Test262.ParameterScope.Observed
#print axioms JsProof.Test262.ParameterScope.Program.distinct
#print axioms JsProof.Test262.ParameterScope.parsed
#print axioms JsProof.Test262.ParameterScope.resolve_iff
#print axioms JsProof.Test262.ParameterScope.Store.put_here
#print axioms JsProof.Test262.ParameterScope.Store.put_elsewhere
#print axioms JsProof.Test262.ParameterScope.Store.put_distinct
#print axioms JsProof.Test262.ParameterScope.read_iff
#print axioms JsProof.Test262.ParameterScope.tdz
#print axioms JsProof.Test262.ParameterScope.host_own
#print axioms JsProof.Test262.ParameterScope.prototype
#print axioms JsProof.Test262.ParameterScope.dispatched
#print axioms JsProof.Test262.ParameterScope.Dispatch.argument
#print axioms JsProof.Test262.ParameterScope.assigned
#print axioms JsProof.Test262.ParameterScope.invoked_iff
#print axioms JsProof.Test262.ParameterScope.saved
#print axioms JsProof.Test262.ParameterScope.separated
#print axioms JsProof.Test262.ParameterScope.copied_binding
#print axioms JsProof.Test262.ParameterScope.evaluated
#print axioms JsProof.Test262.ParameterScope.prepared
#print axioms JsProof.Test262.ParameterScope.delivered
#print axioms JsProof.Test262.ParameterScope.waiting
#print axioms JsProof.Test262.ParameterScope.executed
#print axioms JsProof.Test262.ParameterScope.actual
#print axioms JsProof.Test262.ParameterScope.observed
#print axioms JsProof.Test262.ParameterScope.all_observed
#print axioms JsProof.Test262.ParameterScope.Program.success
#print axioms JsProof.Test262.ParameterScope.pass
#print axioms JsProof.Test262.ParameterScope.Program.reserves
#print axioms JsProof.Test262.ParameterScope.Program.destinations
#print axioms JsProof.Test262.ParameterScope.scope_here
#print axioms JsProof.Test262.ParameterScope.global_write
#print axioms JsProof.Test262.ParameterScope.initial_write
#print axioms JsProof.Test262.ParameterScope.Evaluated.private_frames
#print axioms JsProof.Test262.ParameterScope.Prepared.frames
#print axioms JsProof.Test262.ParameterScope.Executed.local_state
#print axioms JsProof.Test262.ParameterScope.Executed.saved_state
#print axioms JsProof.Test262.ParameterScope.Store.patch_elsewhere
#print axioms JsProof.Test262.ParameterScope.Store.patch_distinct
#print axioms JsProof.Test262.ParameterScope.Store.patch_here
#print axioms JsProof.Test262.ParameterScope.Executed.final_state
#print axioms JsProof.Test262.ParameterScope.Executed.saved_variable
#print axioms JsProof.Test262.ParameterScope.Executed.returned_state
#print axioms JsProof.Test262.ParameterScope.Executed.final_variable
#print axioms JsProof.Test262.ParameterScope.Executed.final_parameter
#print axioms JsProof.Test262.ParameterScope.Executed.saved_probe
#print axioms JsProof.Test262.ParameterScope.Executed.other_global
#print axioms JsProof.Test262.ParameterScope.base_value
#print axioms JsProof.Test262.ParameterScope.Prepared.initial_probes
#print axioms JsProof.Test262.ParameterScope.invoke_saved
#print axioms JsProof.Test262.ParameterScope.Executed.body_prediction
#print axioms JsProof.Test262.ParameterScope.Executed.parameter_prediction
#print axioms JsProof.Test262.ParameterScope.Pass.activates

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};outer='moved';}evaluate();outer='changed';assert.sameValue(fromInit(),'changed');assert.sameValue(fromBody(),'moved');assert.sameValue(outer,'changed');" = true := by kernel_rfl
example : accepted "var fromBody;({set keep(input=null){var outer='local';fromBody=function(){return outer;};}}.keep=null);var outer='declared';assert.sameValue(fromBody(),'local');assert.sameValue(outer,'declared');" = true := by kernel_rfl
example : accepted "var fromBody;var C=class{static keep(outer=null){var outer='local';fromBody=function(){return outer;};}};C.keep(7);var outer='outer';assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var fromBody;(function(input=null){var unrelated='local';fromBody=function(){return outer;};}());var outer='outer';assert.sameValue(fromBody(),'outer');assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var fromBody;((input=null)=>{var unrelated='local';fromBody=function(){return input;};})();var outer='outer';assert.sameValue(fromBody(),null);assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var fromBody;class C{*keep(input=null){var unrelated='local';fromBody=function(){return input;};}}C.prototype.keep(22).next();var outer='outer';assert.sameValue(fromBody(),22);assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;var C=class{set keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};outer='\\uDFFF';}};C.prototype.keep=undefined;outer='\\uD800';assert.sameValue(fromInit(),'\\uD800');assert.sameValue(fromBody(),'\\uDFFF');assert.sameValue(outer,'\\uD800');" = true := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;class C{static *keep(input=fromInit=function(){return outer;}){var outer=-0;fromBody=function(){return outer;};}}C.keep().next();outer=NaN;assert.sameValue(fromInit(),NaN);assert.sameValue(fromBody(),-0);assert.sameValue(outer,NaN);" = true := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function* evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return /* no terminator */ outer;};}evaluate().next();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = true := by kernel_rfl
example : accepted "var outer=false;var fromInit,fromBody;class C{static set keep(input=fromInit=function(){return outer;}){var outer=null;fromBody=function(){return outer;};}}C.keep=undefined;outer=true;assert.sameValue(fromInit(),true);assert.sameValue(fromBody(),null);assert.sameValue(outer,true);" = true := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;({keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};outer='😀';}}.keep());outer=undefined;assert.sameValue(fromInit(),undefined);assert.sameValue(fromBody(),'😀');assert.sameValue(outer,undefined);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'outer');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();assert.sameValue(fromInit(),'local');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();outer='changed';assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'changed');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};outer='changed';}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;var C=class{keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}};C.prototype.keep();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'local');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;((input=fromInit=function(){return outer;})=>{var outer='local';fromBody=function(){return\nouter;};})();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;({set keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return/*\r*/outer;};}}.keep=undefined);assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return/*\u2028*/outer;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;({*keep(input=fromInit=function(){return outer;}){var outer=-0;fromBody=function(){return outer;};}}.keep().next());assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),0);assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer=NaN;var fromInit,fromBody;class C{*keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}}C.prototype.keep().next();assert.sameValue(fromInit(),'NaN');assert.sameValue(fromBody(),'local');assert.sameValue(outer,NaN);" = false := by kernel_rfl
example : accepted "var fromBody;function evaluate(outer=null){var outer='local';fromBody=function(){return outer;};}evaluate(11);var outer='outer';assert.sameValue(fromBody(),11);assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var fromBody;var C=class{static set keep(input=null){var unrelated='local';fromBody=function(){return input;};}};C.keep=0;var outer='outer';assert.sameValue(fromBody(),null);assert.sameValue(outer,'outer');" = false := by kernel_rfl

-- Arrow restrictions, malformed bindings and duplicate lexical declarations.
example : accepted "var outer='outer';var fromInit,fromBody;((input=fromInit=function(){return outer;})\n=>{var outer='local';fromBody=function(){return outer;};})();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;((input=fromInit=function(){return outer;})/*\n*/=>{var outer='local';fromBody=function(){return outer;};})();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;((input=fromInit=function(){return outer;})/* */=>{var outer='local';fromBody=function(){return outer;};})();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(for=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;class C{keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};let outer;}}C.prototype.keep();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;var C=class{set keep(arguments=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}};C.prototype.keep=undefined;assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function* evaluate(yield=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate().next();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var outer='outer';var fromInit,fromBody;({*keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}}.keep());assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;((input=fromInit=function(){return outer;})=>{var outer='local';fromBody=function(){return outer;};})(false);assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;var C=class{static set keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}};C.keep=null;assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;class C{keep(fromInit=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}}C.prototype.keep();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;class C{static keep(input=fromInit=function(){return outer;}){var fromBody='local';fromBody=function(){return fromBody;};}}C.keep();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(outer=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;({keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return missing;};}}.keep());assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var fromBody;function evaluate(input=null){var outer='local';undeclaredProbe=function(){return outer;};}evaluate();var outer='outer';assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;var C=class{static *keep(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}};C.keep().next();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');throw 1;" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function* evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};yield 0;}evaluate().next();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;(function(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return outer;};}());outer='second';outer='third';assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromBody;function evaluate(input=fromInit=function(){return outer;}){var outer='local';fromBody=function(){return\nouter;};}evaluate();assert.sameValue(fromInit(),'outer');assert.sameValue(fromBody(),undefined);assert.sameValue(outer,'outer');" = false := by kernel_rfl
example : accepted "var outer='outer';var fromInit,fromInit;class C{keep(input=fromInit=function(){return outer;}){var outer='local';fromInit=function(){return outer;};}}C.prototype.keep();assert.sameValue(fromInit(),'outer');assert.sameValue(fromInit(),'local');assert.sameValue(outer,'outer');" = false := by kernel_rfl


def readPair (body : String) : Option (Datum × Datum) := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  let r ← p.run
  let a :: b :: _ := p.checks | none
  return (← a.actual r.final,← b.actual r.final)

-- Even false source assertions cannot influence the two actual values.
example : readPair "var x=1;var a,b;function f(t=a=function(){return x;}){var x=2;b=function(){return x;};x=3;}f();x=4;assert.sameValue(a(),1);assert.sameValue(b(),2);" =
    some (.number (.ofNat 4),.number (.ofNat 3)) := by kernel_rfl

end Tests
end JsProof.Test262.ParameterScope
