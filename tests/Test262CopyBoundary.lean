import Test262Copy
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.CopyScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem malformed_marker : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({.. .o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unresolved_source : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...unknown}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem reserved_name : accepted "var o={__proto__:null};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem helper_shadow : accepted "var assert={};var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem symbol_shadow : accepted "let Symbol={};var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem property_as_name : accepted "var o={};Object.defineProperty(o,a,{value:2,writable:false,enumerable:true,configurable:false});var callCount=0;new function(obj){verifyProperty(obj,\"a\",{value:2,enumerable:true,writable:true,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem verify_as_name : accepted "var o={};Object.defineProperty(o,\"a\",{value:2,writable:false,enumerable:true,configurable:false});var callCount=0;new function(obj){verifyProperty(obj,a,{value:2,enumerable:true,writable:true,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem duplicate_attribute : accepted "var o={};Object.defineProperty(o,\"a\",{value:2,value:3,enumerable:true,configurable:false});var callCount=0;new function(obj){verifyProperty(obj,\"a\",{value:2,enumerable:true,writable:true,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unrecognized_attribute : accepted "var o={};Object.defineProperty(o,\"a\",{value:2,writable:false,enumerable:true,other:false});var callCount=0;new function(obj){verifyProperty(obj,\"a\",{value:2,enumerable:true,writable:true,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem getter_writable : accepted "var calls=[];var o={get z(){calls.push(\"z\")},get a(){calls.push(\"a\")}};Object.defineProperty(o,1,{get:()=>{calls.push(1)},writable:true});Object.defineProperty(o,Symbol(\"t\"),{get:()=>{calls.push(\"s\")},enumerable:true});var callCount=0;(function(obj){assert.compareArray(calls,[1,\"z\",\"a\",\"s\"]);assert.sameValue(Object.keys(obj).length,3);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem using_proxy : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...new Proxy(o,{})}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem increment_gap : accepted "var getterCallCount=0;var o={get a(){return + +getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,1);assert.sameValue(getterCallCount,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem increment_newline : accepted "var getterCallCount=0;var o={get a(){return\n++getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,1);assert.sameValue(getterCallCount,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem increment_wrong_token : accepted "var getterCallCount=0;var o={get a(){return !getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,1);assert.sameValue(getterCallCount,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem wrong_increment : accepted "var getterCallCount=0;var o={get a(){return getterCallCount++;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,1);assert.sameValue(getterCallCount,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem return_crlf : accepted "var o={get a(){return\r\n42;}};var callCount=0;(function(obj){verifyProperty(obj,\"a\",{value:42,enumerable:true,writable:true,configurable:true});callCount+=1;}.apply(null,[{...o}]));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem extra_body : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;alert();}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem nonlocal_write : accepted "var o={get x(){delete o.a;o2.b=8;o.c=9;},a:1,b:2};var callCount=0;new function(obj){assert.sameValue(obj.hasOwnProperty(\"x\"),true);assert.sameValue(obj.hasOwnProperty(\"a\"),false);assert.sameValue(obj.b,8);assert.sameValue(obj.hasOwnProperty(\"c\"),false);assert.sameValue(o.c,9);assert.sameValue(Object.keys(obj).length,2);callCount+=1;}({...o});assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem asi_gap : accepted "var executedGetter=false;var o={a:9};var callCount=0;(function(obj){assert.sameValue(obj.a,9) assert.sameValue(executedGetter,false);callCount+=1;}.apply(null,[{get a(){executedGetter=true;},...o}]));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem arrow_asi : accepted "var calls=[];var o={get z(){calls.push(\"z\")},get a(){calls.push(\"a\")}};Object.defineProperty(o,1,{get:()\n=>{calls.push(1)},enumerable:true});Object.defineProperty(o,Symbol(\"t\"),{get:()=>{calls.push(\"s\")},enumerable:true});var callCount=0;(function(obj){assert.compareArray(calls,[1,\"z\",\"a\",\"s\"]);assert.sameValue(Object.keys(obj).length,3);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem shadowed_method : accepted "var o={hasOwnProperty:0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unsupported_object : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...null,...42}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem unsafe_integer : accepted "var o={a:9007199254740993};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);" = false := by kernel_rfl

theorem extra_after : accepted "var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);obj.b=2;" = false := by kernel_rfl

end JsProof.Test262.CopyScripts.Boundary

#print axioms JsProof.Test262.CopyScripts.Boundary.malformed_marker
#print axioms JsProof.Test262.CopyScripts.Boundary.unresolved_source
#print axioms JsProof.Test262.CopyScripts.Boundary.reserved_name
#print axioms JsProof.Test262.CopyScripts.Boundary.helper_shadow
#print axioms JsProof.Test262.CopyScripts.Boundary.symbol_shadow
#print axioms JsProof.Test262.CopyScripts.Boundary.property_as_name
#print axioms JsProof.Test262.CopyScripts.Boundary.verify_as_name
#print axioms JsProof.Test262.CopyScripts.Boundary.duplicate_attribute
#print axioms JsProof.Test262.CopyScripts.Boundary.unrecognized_attribute
#print axioms JsProof.Test262.CopyScripts.Boundary.getter_writable
#print axioms JsProof.Test262.CopyScripts.Boundary.using_proxy
#print axioms JsProof.Test262.CopyScripts.Boundary.increment_gap
#print axioms JsProof.Test262.CopyScripts.Boundary.increment_newline
#print axioms JsProof.Test262.CopyScripts.Boundary.increment_wrong_token
#print axioms JsProof.Test262.CopyScripts.Boundary.wrong_increment
#print axioms JsProof.Test262.CopyScripts.Boundary.return_crlf
#print axioms JsProof.Test262.CopyScripts.Boundary.extra_body
#print axioms JsProof.Test262.CopyScripts.Boundary.nonlocal_write
#print axioms JsProof.Test262.CopyScripts.Boundary.asi_gap
#print axioms JsProof.Test262.CopyScripts.Boundary.arrow_asi
#print axioms JsProof.Test262.CopyScripts.Boundary.shadowed_method
#print axioms JsProof.Test262.CopyScripts.Boundary.unsupported_object
#print axioms JsProof.Test262.CopyScripts.Boundary.unsafe_integer
#print axioms JsProof.Test262.CopyScripts.Boundary.extra_after
