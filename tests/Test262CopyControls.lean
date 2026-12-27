import Test262Copy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CopyScripts.Controls

private def checked (p : Profile) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check p ss)
    | none => none
  | .error _ => none

theorem getter_once : checked .plain r#"var getterCallCount=0;var o={get a(){return ++getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,1);assert.sameValue(getterCallCount,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem getter_once_wrong : checked .plain r#"var getterCallCount=0;var o={get a(){return ++getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(obj.a,2);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem repeated_spread : checked .plain r#"let getterCallCount=0;let o={get a(){return ++getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,2);assert.sameValue(Object.keys(obj).length,1);callCount+=1;}.apply(null,[{...o,a:7,...o}]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem repeated_spread_wrong : checked .plain r#"let getterCallCount=0;let o={get a(){return ++getterCallCount;}};var callCount=0;(function(obj){assert.sameValue(obj.a,7);callCount+=1;}.apply(null,[{...o,a:7,...o}]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem same_snapshot : checked .plain r#"var o={get x(){delete o.a;o.b=8;o.c=9;},a:1,b:2};var callCount=0;new function(obj){assert.sameValue(obj.hasOwnProperty("x"),true);assert.sameValue(obj.hasOwnProperty("a"),false);assert.sameValue(obj.b,8);assert.sameValue(obj.hasOwnProperty("c"),false);assert.sameValue(o.c,9);assert.sameValue(Object.keys(obj).length,2);callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem same_snapshot_wrong : checked .plain r#"var o={get x(){delete o.a;o.b=8;o.c=9;},a:1,b:2};var callCount=0;new function(obj){assert.sameValue(obj.hasOwnProperty("c"),true);callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem future_snapshot : checked .plain r#"var o={a:1,b:2};var o2={get x(){delete o.a;o.b=8;o.c=9;}};var callCount=0;(function(obj){assert.sameValue(obj.hasOwnProperty("a"),false);assert.sameValue(obj.b,8);assert.sameValue(obj.c,9);assert.sameValue(Object.keys(obj).length,3);callCount+=1;}({...o2,...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem future_snapshot_wrong : checked .plain r#"var o={a:1,b:2};var o2={get x(){delete o.a;o.b=8;o.c=9;}};var callCount=0;(function(obj){assert.sameValue(obj.hasOwnProperty("a"),true);callCount+=1;}({...o2,...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem copy_over_accessor : checked .plain r#"var executedGetter=false;var o={a:9};var callCount=0;(function(obj){assert.sameValue(obj.a,9);assert.sameValue(executedGetter,false);callCount+=1;}.apply(null,[{get a(){executedGetter=true;},...o}]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem copy_over_accessor_wrong : checked .plain r#"var executedGetter=false;var o={a:9};var callCount=0;(function(obj){assert.sameValue(executedGetter,true);callCount+=1;}.apply(null,[{get a(){executedGetter=true;},...o}]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem literal_getter : checked .plain r#"let executedGetter=false;var callCount=0;new function(obj){assert.sameValue(Object.keys(obj).length,1);assert.sameValue(executedGetter,false);assert.sameValue(obj.a,undefined);assert.sameValue(executedGetter,true);callCount+=1;}({...null,get a(){executedGetter=true;}});assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem literal_getter_wrong : checked .plain r#"let executedGetter=false;var callCount=0;new function(obj){assert.sameValue(Object.keys(obj).length,1);assert.sameValue(executedGetter,true);callCount+=1;}({...null,get a(){executedGetter=true;}});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem symbol_count : checked .plain r#"let symbol=Symbol("q");var o={x:5};o[symbol]=42;var callCount=0;(function(obj){assert.sameValue(obj[symbol],42);assert.sameValue(Object.keys(obj).length,1);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem symbol_count_wrong : checked .plain r#"let symbol=Symbol("q");var o={x:5};o[symbol]=42;var callCount=0;(function(obj){assert.sameValue(Object.keys(obj).length,2);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem symbol_text : checked .plain r#"var callCount=0;(function(obj){assert.sameValue(obj.a.toString(),"Symbol(tag)");callCount+=1;}({...null,a:Symbol("tag")}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem symbol_text_wrong : checked .plain r#"var callCount=0;(function(obj){assert.sameValue(obj.a.toString(),"tag");callCount+=1;}({...null,a:Symbol("tag")}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem identity : checked .plain r#"var o={a:1};let o2={a:1};var callCount=0;new function(obj){assert(Object.is(obj.b,o));callCount+=1;}({...o,b:o});assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem identity_wrong : checked .plain r#"var o={a:1};let o2={a:1};var callCount=0;new function(obj){assert(Object.is(obj.b,o2));callCount+=1;}({...o,b:o});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem negative_zero : checked .plain r#"var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,-0);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem negative_zero_wrong : checked .plain r#"var o={a:-0};var callCount=0;(function(obj){assert.sameValue(obj.a,0);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem hidden : checked .plain r#"var o={};Object.defineProperty(o,"a",{value:2,enumerable:false});var callCount=0;(function(obj){assert.sameValue(obj.a,1);assert.sameValue(Object.keys(obj).length,1);callCount+=1;}.apply(null,[{a:1,...o}]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem hidden_wrong : checked .plain r#"var o={};Object.defineProperty(o,"a",{value:2,enumerable:false});var callCount=0;(function(obj){assert.sameValue(obj.a,2);callCount+=1;}.apply(null,[{a:1,...o}]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem ignored_nullish : checked .plain r#"var callCount=0;(function(obj){assert.sameValue(obj.hasOwnProperty("b"),true);assert.sameValue(obj.a,null);assert.sameValue(Object.keys(obj).length,2);callCount+=1;}({...undefined,a:null,...null,b:undefined}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem ignored_nullish_wrong : checked .plain r#"var callCount=0;(function(obj){assert.sameValue(obj.hasOwnProperty("b"),false);callCount+=1;}({...undefined,a:null,...null,b:undefined}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem flags_replaced : checked .properties r#"var o={};Object.defineProperty(o,"a",{value:2,writable:false,enumerable:true,configurable:false});var callCount=0;new function(obj){verifyProperty(obj,"a",{value:2,enumerable:true,writable:true,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem flags_replaced_wrong : checked .properties r#"var o={};Object.defineProperty(o,"a",{value:2,writable:false,enumerable:true,configurable:false});var callCount=0;new function(obj){verifyProperty(obj,"a",{value:2,enumerable:true,writable:false,configurable:true});callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem delete_visible : checked .properties r#"var o={a:5,b:9};var callCount=0;(function(obj){verifyProperty(obj,"a",{value:5,enumerable:true,writable:true,configurable:true});assert.sameValue(obj.a,undefined);assert.sameValue(Object.keys(obj).length,1);assert.sameValue(obj.b,9);assert.sameValue(o.a,5);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem delete_visible_wrong : checked .properties r#"var o={a:5,b:9};var callCount=0;(function(obj){verifyProperty(obj,"a",{value:5,enumerable:true,writable:true,configurable:true});assert.sameValue(obj.a,5);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem descriptor_from_getter : checked .properties r#"var o={get a(){return 42;}};var callCount=0;(function(obj){verifyProperty(obj,"a",{value:42,enumerable:true,writable:true,configurable:true});callCount+=1;}.apply(null,[{...o}]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem descriptor_from_getter_wrong : checked .properties r#"var o={get a(){return 42;}};var callCount=0;(function(obj){verifyProperty(obj,"a",{value:43,enumerable:true,writable:true,configurable:true});callCount+=1;}.apply(null,[{...o}]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem key_order : checked .compare r#"var calls=[];var o={get z(){calls.push("z")},get a(){calls.push("a")}};Object.defineProperty(o,1,{get:()=>{calls.push(1)},enumerable:true});Object.defineProperty(o,Symbol("t"),{get:()=>{calls.push("s")},enumerable:true});var callCount=0;(function(obj){assert.compareArray(calls,[1,"z","a","s"]);assert.sameValue(Object.keys(obj).length,3);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem key_order_wrong : checked .compare r#"var calls=[];var o={get z(){calls.push("z")},get a(){calls.push("a")}};Object.defineProperty(o,1,{get:()=>{calls.push(1)},enumerable:true});Object.defineProperty(o,Symbol("t"),{get:()=>{calls.push("s")},enumerable:true});var callCount=0;(function(obj){assert.compareArray(calls,["z","a",1,"s"]);callCount+=1;}({...o}));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem different_symbols : checked .compare r#"var calls=[];var o={};Object.defineProperty(o,Symbol("s"),{get:()=>{calls.push(1)},enumerable:true});Object.defineProperty(o,Symbol("s"),{get:()=>{calls.push(2)},enumerable:true});var callCount=0;new function(obj){assert.compareArray(calls,[1,2]);assert.sameValue(Object.keys(obj).length,0);callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem different_symbols_wrong : checked .compare r#"var calls=[];var o={};Object.defineProperty(o,Symbol("s"),{get:()=>{calls.push(1)},enumerable:true});Object.defineProperty(o,Symbol("s"),{get:()=>{calls.push(2)},enumerable:true});var callCount=0;new function(obj){assert.compareArray(calls,[2]);callCount+=1;}({...o});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem stable_slot : checked .compare r#"var calls=[];var o={a:0,get b(){calls.push("b")},get a(){calls.push("a")}};var callCount=0;(function(obj){assert.compareArray(calls,["a","b"]);callCount+=1;}.apply(null,[{...o}]));assert.sameValue(callCount,1);"# = some true := by kernel_rfl

theorem stable_slot_wrong : checked .compare r#"var calls=[];var o={a:0,get b(){calls.push("b")},get a(){calls.push("a")}};var callCount=0;(function(obj){assert.compareArray(calls,["b","a"]);callCount+=1;}.apply(null,[{...o}]));assert.sameValue(callCount,1);"# = some false := by kernel_rfl

end JsProof.Test262.CopyScripts.Controls

#print axioms JsProof.Test262.CopyScripts.Controls.getter_once
#print axioms JsProof.Test262.CopyScripts.Controls.getter_once_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.repeated_spread
#print axioms JsProof.Test262.CopyScripts.Controls.repeated_spread_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.same_snapshot
#print axioms JsProof.Test262.CopyScripts.Controls.same_snapshot_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.future_snapshot
#print axioms JsProof.Test262.CopyScripts.Controls.future_snapshot_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.copy_over_accessor
#print axioms JsProof.Test262.CopyScripts.Controls.copy_over_accessor_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.literal_getter
#print axioms JsProof.Test262.CopyScripts.Controls.literal_getter_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.symbol_count
#print axioms JsProof.Test262.CopyScripts.Controls.symbol_count_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.symbol_text
#print axioms JsProof.Test262.CopyScripts.Controls.symbol_text_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.identity
#print axioms JsProof.Test262.CopyScripts.Controls.identity_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.negative_zero
#print axioms JsProof.Test262.CopyScripts.Controls.negative_zero_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.hidden
#print axioms JsProof.Test262.CopyScripts.Controls.hidden_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.ignored_nullish
#print axioms JsProof.Test262.CopyScripts.Controls.ignored_nullish_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.flags_replaced
#print axioms JsProof.Test262.CopyScripts.Controls.flags_replaced_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.delete_visible
#print axioms JsProof.Test262.CopyScripts.Controls.delete_visible_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.descriptor_from_getter
#print axioms JsProof.Test262.CopyScripts.Controls.descriptor_from_getter_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.key_order
#print axioms JsProof.Test262.CopyScripts.Controls.key_order_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.different_symbols
#print axioms JsProof.Test262.CopyScripts.Controls.different_symbols_wrong
#print axioms JsProof.Test262.CopyScripts.Controls.stable_slot
#print axioms JsProof.Test262.CopyScripts.Controls.stable_slot_wrong
