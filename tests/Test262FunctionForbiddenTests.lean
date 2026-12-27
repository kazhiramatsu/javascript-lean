import Test262FunctionForbiddenFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.FunctionRestricted.Program.check
#print axioms JsProof.Test262.FunctionRestricted.Program.Success
#print axioms JsProof.Test262.FunctionRestricted.Pass
#print axioms JsProof.Test262.FunctionRestricted.parse
#print axioms JsProof.Test262.FunctionRestricted.lexAll
#print axioms JsProof.Test262.FunctionRestricted.Entry
#print axioms JsProof.Test262.FunctionRestricted.Finished
#print axioms JsProof.Test262.FunctionRestricted.Program.restricted
#print axioms JsProof.Test262.FunctionRestricted.ordinary_strict
#print axioms JsProof.Test262.FunctionRestricted.indirect_strict
#print axioms JsProof.Test262.FunctionRestricted.parsed
#print axioms JsProof.Test262.FunctionRestricted.Binding.not_own
#print axioms JsProof.Test262.FunctionRestricted.enters_iff
#print axioms JsProof.Test262.FunctionRestricted.Program.finished
#print axioms JsProof.Test262.FunctionRestricted.Program.success
#print axioms JsProof.Test262.FunctionRestricted.pass
#print axioms JsProof.Test262.FunctionRestricted.Program.detect
#print axioms JsProof.Test262.FunctionRestricted.Program.sloppy_iff
#print axioms JsProof.Test262.FunctionRestricted.Program.standard
#print axioms JsProof.Test262.FunctionRestricted.Program.witness

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var count=0;function action(){\"use strict\";assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;}action();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;var action;action=()=>{assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;var action;action=function*(){assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action().next();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=100;var action;action=function(){\"use strict\";assert.sameValue(action.hasOwnProperty(\"arguments\"),false);count++;};action();assert.sameValue(count,101);" = true := by kernel_rfl
example : accepted "var count=9007199254740990;function* action(){assert.sameValue(action.hasOwnProperty(\"arguments\"),false);count++;}action().next().value;assert.sameValue(count,9007199254740991);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function* action(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&false){Object.defineProperty(work,\"caller\",{});}  var answer=work();  if(desc&&desc.configurable&&false){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;}action().next();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=function*(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{value:7});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action().next();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=function(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{value:9007199254740991});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,9007199254740991);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function action(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&false){assert.sameValue(answer,3);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;}action();assert.sameValue(count,1);" = true := by kernel_rfl
example : accepted "var count=0;var action;action=() /* ok */ =>{assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,1);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var count=0;function action(){\"use strict\";assert.sameValue(action.hasOwnProperty(\"caller\"),true);count++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=()=>{assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,0);" = false := by kernel_rfl
example : accepted "var count=0;function* action(){assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function* action(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;}action().next();assert.sameValue(count,3);" = false := by kernel_rfl

-- Absent in a stock realm, but a permitted ordinary extension exposes a failed assertion.
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function action(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 2}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,3);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function* action(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&false){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;}action().next();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl

-- Invalid function declarations, ASI boundaries and bindings.
example : accepted "var count=0;var action;action=()\n=>{assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=() /*\u2028*/ =>{assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=function*(){assert.sameValue(action.hasOwnProperty(\"caller\"),false);count/*\n*/++;};action().next();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;function action(){\"use strict\";assert.sameValue(action.hasOwnProperty(\"caller\"),false);count\n++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer! ==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var desc=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")??work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;function eval(){\"use strict\";assert.sameValue(eval.hasOwnProperty(\"caller\"),false);count++;}eval();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;function arguments(){\"use strict\";assert.sameValue(arguments.hasOwnProperty(\"caller\"),false);count++;}arguments();assert.sameValue(count,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var count=0;function action(){assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;function action(){\"use\\x20strict\";assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;}action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use\\u0020strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return\nwork.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return /*\n*/7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==answer){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;other=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,work);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=()=>{assert.sameValue(work.hasOwnProperty(\"caller\"),false);count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=function*(){assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;};work().next();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;var Object;Object=function(){\"use strict\";assert.sameValue(Object.hasOwnProperty(\"caller\"),false);count++;};Object();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;function desc(){\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var answer=work();  if(desc&&desc.configurable&&true){assert.sameValue(answer,7);}  if(answer!==absent){assert.notSameValue(answer,desc);}count++;}desc();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var absent=Symbol();function work(){return work.hasOwnProperty(\"caller\")?work.caller:absent;}var count=0;var action;action=()=>{\"use strict\";let desc=Object.getOwnPropertyDescriptor(work,\"caller\");  if(desc&&desc.configurable&&true){Object.defineProperty(work,\"caller\",{get(){return 7}});}  var count=work();  if(desc&&desc.configurable&&true){assert.sameValue(count,7);}  if(count!==absent){assert.notSameValue(count,action);}count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl
example : accepted "var count=0;function action(){\"use strict\";assert.sameValue(action.hasOwnProperty(\"caller\"),false);count++;}action();assert.sameValue(count,1);assert.sameValue(1,2);" = false := by kernel_rfl
example : accepted "var count=0;var action;action=()=>{assert.sameValue(action.hasOwnProperty(\"name\"),false);count++;};action();assert.sameValue(count,1);" = false := by kernel_rfl

theorem ordinaryRequiresDirective :
    (Binding.mk "example" .ordinary true false).restricted = false := by kernel_rfl

theorem noArrowDeclaration :
    (Binding.mk "example" .arrow true true).restricted = false := by kernel_rfl

theorem generatorNeedsResume : ¬ Entry .generator .call := by
  intro entered
  cases entered

#print axioms JsProof.Test262.FunctionRestricted.Tests.ordinaryRequiresDirective
#print axioms JsProof.Test262.FunctionRestricted.Tests.noArrowDeclaration
#print axioms JsProof.Test262.FunctionRestricted.Tests.generatorNeedsResume

end Tests
end JsProof.Test262.FunctionRestricted
