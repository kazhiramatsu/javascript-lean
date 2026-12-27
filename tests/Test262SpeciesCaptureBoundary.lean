import Test262SpeciesCapture
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesCaptures.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved_arguments : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var arguments=[1,4,7,9]; arguments.constructor={}; arguments.constructor[Symbol.species]=Build; answer=arguments.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_intrinsic : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var Array=[1,4,7,9]; Array.constructor={}; Array.constructor[Symbol.species]=Build; answer=Array.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_symbol : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var Symbol=[1,4,7,9]; Symbol.constructor={}; Symbol.constructor[Symbol.species]=Build; answer=Symbol.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_assertion : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var assert=[1,4,7,9]; assert.constructor={}; assert.constructor[Symbol.species]=Build; answer=assert.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_builtin : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var Object=[1,4,7,9]; Object.constructor={}; Object.constructor[Symbol.species]=Build; answer=Object.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_inherited : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var constructor=[1,4,7,9]; constructor.constructor={}; constructor.constructor[Symbol.species]=Build; answer=constructor.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_harness : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var Test262Error=[1,4,7,9]; Test262Error.constructor={}; Test262Error.constructor[Symbol.species]=Build; answer=Test262Error.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem reserved_keyword : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var return=[1,4,7,9]; return.constructor={}; return.constructor[Symbol.species]=Build; answer=return.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem duplicate_receiver : accepted "var owner,owner,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;owner=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(owner.length,1); assert.sameValue(owner[0],0); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem duplicate_function : accepted "var owner,Build,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;Build=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(Build.length,1); assert.sameValue(Build[0],0); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem duplicate_result : accepted "var owner,received,items; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(items,original);" = false := by kernel_rfl

theorem duplicate_existing : accepted "var owner,received,answer; var hits=0; var owner=[]; var Build=function(){hits+=1;owner=this;received=arguments;return owner;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,owner);" = false := by kernel_rfl

theorem duplicate_count : accepted "var owner,received,answer; var received=0; var original=[]; var Build=function(){received+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(received,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem duplicate_fn : accepted "var owner,received,answer; var hits=0; var original=[]; var hits=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=hits; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),hits.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_hole : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[2,,3]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_math : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[Math.pow(2,32)-1]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_ref : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[Number.MAX_SAFE_INTEGER]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_nested : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[[3,4]]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_name : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[Build]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_fraction : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1.1]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_bigint : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1n]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem item_symbol : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[Symbol.species]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem asi_lf : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return\noriginal;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem asi_cr : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return\roriginal;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem asi_crlf : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return\r\noriginal;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem asi_comment : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return/* \n */original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem wrong_target : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;owner=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem formal_parameter : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(x){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem changed_closure : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){sideEffect();hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem receiver_assigned_late : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;received=arguments;owner=this;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem missing_return : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem different_return : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return owner;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem other_counter : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){seen+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem not_fresh : accepted "var owner,received,answer; var hits=0; var original={}; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem wrong_assign : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; original.constructor[Symbol.species]=Build; answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem different_constructor : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Array; answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem different_symbol : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.iterator]=Build; answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem wrong_output : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; original=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem mismatched_array : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=original.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem different_callback : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){throw 1;}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem extra_definition : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; received=items;answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem unknown_target : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,missing);" = false := by kernel_rfl

theorem extra_read : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice(1,-1); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[1],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem array_argument : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice([],3); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem post_effect : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);sideEffect();" = false := by kernel_rfl

theorem mutate_arguments : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;received[0]=42;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem expression_value : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2+2); assert.sameValue(answer,original);" = false := by kernel_rfl

theorem open_comment : accepted "var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.map(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],4); assert.sameValue(answer,original); /*" = false := by kernel_rfl

end JsProof.Test262.SpeciesCaptures.Boundary

#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_arguments
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_intrinsic
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_symbol
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_assertion
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_builtin
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_inherited
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_harness
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.reserved_keyword
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_receiver
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_function
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_result
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_existing
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_count
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.duplicate_fn
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_hole
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_math
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_ref
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_nested
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_name
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_fraction
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_bigint
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.item_symbol
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.asi_lf
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.asi_cr
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.asi_crlf
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.asi_comment
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.wrong_target
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.formal_parameter
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.changed_closure
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.receiver_assigned_late
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.missing_return
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.different_return
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.other_counter
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.not_fresh
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.wrong_assign
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.different_constructor
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.different_symbol
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.wrong_output
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.mismatched_array
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.different_callback
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.extra_definition
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.unknown_target
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.extra_read
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.array_argument
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.post_effect
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.mutate_arguments
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.expression_value
#print axioms JsProof.Test262.SpeciesCaptures.Boundary.open_comment
