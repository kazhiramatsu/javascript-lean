import Test262SpeciesProbe
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesProbes.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved_helper : accepted "assert.sameValue(isConstructor(parseInt),false); var isConstructor=[5,2]; var hits=3; var record=function(){hits+=1;}; isConstructor.constructor={}; isConstructor.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){isConstructor.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_intrinsic : accepted "assert.sameValue(isConstructor(parseInt),false); var parseInt=[5,2]; var hits=3; var record=function(){hits+=1;}; parseInt.constructor={}; parseInt.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){parseInt.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_constructorName : accepted "assert.sameValue(isConstructor(parseInt),false); var Number=[5,2]; var hits=3; var record=function(){hits+=1;}; Number.constructor={}; Number.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){Number.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_symbolName : accepted "assert.sameValue(isConstructor(parseInt),false); var Symbol=[5,2]; var hits=3; var record=function(){hits+=1;}; Symbol.constructor={}; Symbol.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){Symbol.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_assertion : accepted "assert.sameValue(isConstructor(parseInt),false); var assert=[5,2]; var hits=3; var record=function(){hits+=1;}; assert.constructor={}; assert.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){assert.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_reflectName : accepted "assert.sameValue(isConstructor(parseInt),false); var Reflect=[5,2]; var hits=3; var record=function(){hits+=1;}; Reflect.constructor={}; Reflect.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){Reflect.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_inherited : accepted "assert.sameValue(isConstructor(parseInt),false); var valueOf=[5,2]; var hits=3; var record=function(){hits+=1;}; valueOf.constructor={}; valueOf.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){valueOf.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_argumentsName : accepted "assert.sameValue(isConstructor(parseInt),false); var arguments=[5,2]; var hits=3; var record=function(){hits+=1;}; arguments.constructor={}; arguments.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){arguments.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem reserved_evalName : accepted "assert.sameValue(isConstructor(parseInt),false); var eval=[5,2]; var hits=3; var record=function(){hits+=1;}; eval.constructor={}; eval.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){eval.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem callback_helper : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var isConstructor=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(isConstructor);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem callback_counter : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var hits=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(hits);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem callback_owner : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var records=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(records);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem callback_constructorName : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var Number=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(Number);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem counter_helper : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var isConstructor=3; var record=function(){isConstructor+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(isConstructor,3);" = false := by kernel_rfl

theorem counter_owner : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var records=3; var record=function(){records+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.filter(record);}); assert.sameValue(records,3);" = false := by kernel_rfl

theorem probe_alias : accepted "assert.sameValue(isConstructor(Number.parseFloat),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_globalAlias : accepted "assert.sameValue(isConstructor(parseFloat),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_builtin : accepted "assert.sameValue(isConstructor(Array),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_proxy : accepted "assert.sameValue(isConstructor(new Proxy(parseInt,{})),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_expression : accepted "assert.sameValue(isConstructor((parseInt,parseInt)),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_argument : accepted "assert.sameValue(isConstructor(parseInt,0),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem probe_field : accepted "assert.sameValue(isConstructor(parseInt.name),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem target_constructorFn : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Array; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_decimal : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseFloat; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_object : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]={}; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_nonCallable : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=true; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_accessor : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.prototype.parseInt; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_nullSpecies : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=null; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_proxy : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=new Proxy(parseInt,{}); assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_wrapped : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=(parseInt); assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem target_unknown : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=foo; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem missing_helper : accepted "var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem wrong_method : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.flatMap(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice();}); other();" = false := by kernel_rfl

theorem unrelated_receiver : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){other.slice();});" = false := by kernel_rfl

theorem unrelated_target : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; other.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem unrelated_counter : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){counter+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem wrong_assertion : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(record,3);" = false := by kernel_rfl

theorem bad_closure : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(hits){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem callback_invoked : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record());}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem borrowed : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){Array.prototype.map.call(records,record);}); assert.sameValue(hits,3);" = false := by kernel_rfl

theorem implicit_extra : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice(0);});" = false := by kernel_rfl

theorem unsupported_constructor : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor=null; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem altered_symbol : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.iterator]=Number.parseInt; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem member_call : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt(); assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem reassigned : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; Number.parseInt = Array; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem wrong_argument : accepted "assert.sameValue(isConstructor(),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice();});" = false := by kernel_rfl

theorem open_comment : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.slice();}); /*" = false := by kernel_rfl

theorem not_integer_literal_0 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[Number.MAX_SAFE_INTEGER]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem not_integer_literal_1 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[Math.pow(2,32)-1]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem not_integer_literal_2 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[+2]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem not_integer_literal_3 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,,6]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem not_integer_literal_4 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[4.5]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem not_integer_literal_5 : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[4n]; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.splice();});" = false := by kernel_rfl

theorem folded_count : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,Number.MAX_SAFE_INTEGER-9007199254740988);" = false := by kernel_rfl

theorem signed_count : accepted "assert.sameValue(isConstructor(parseInt),false); var records=[5,2]; var hits=3; var record=function(){hits+=1;}; records.constructor={}; records.constructor[Symbol.species]=Number.parseInt; assert.throws(TypeError,function(){records.map(record);}); assert.sameValue(hits,+3);" = false := by kernel_rfl

end JsProof.Test262.SpeciesProbes.Boundary

#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_helper
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_intrinsic
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_constructorName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_symbolName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_assertion
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_reflectName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_inherited
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_argumentsName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reserved_evalName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.callback_helper
#print axioms JsProof.Test262.SpeciesProbes.Boundary.callback_counter
#print axioms JsProof.Test262.SpeciesProbes.Boundary.callback_owner
#print axioms JsProof.Test262.SpeciesProbes.Boundary.callback_constructorName
#print axioms JsProof.Test262.SpeciesProbes.Boundary.counter_helper
#print axioms JsProof.Test262.SpeciesProbes.Boundary.counter_owner
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_alias
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_globalAlias
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_builtin
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_proxy
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_expression
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_argument
#print axioms JsProof.Test262.SpeciesProbes.Boundary.probe_field
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_constructorFn
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_decimal
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_object
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_nonCallable
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_accessor
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_nullSpecies
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_proxy
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_wrapped
#print axioms JsProof.Test262.SpeciesProbes.Boundary.target_unknown
#print axioms JsProof.Test262.SpeciesProbes.Boundary.missing_helper
#print axioms JsProof.Test262.SpeciesProbes.Boundary.wrong_method
#print axioms JsProof.Test262.SpeciesProbes.Boundary.trailing
#print axioms JsProof.Test262.SpeciesProbes.Boundary.unrelated_receiver
#print axioms JsProof.Test262.SpeciesProbes.Boundary.unrelated_target
#print axioms JsProof.Test262.SpeciesProbes.Boundary.unrelated_counter
#print axioms JsProof.Test262.SpeciesProbes.Boundary.wrong_assertion
#print axioms JsProof.Test262.SpeciesProbes.Boundary.bad_closure
#print axioms JsProof.Test262.SpeciesProbes.Boundary.callback_invoked
#print axioms JsProof.Test262.SpeciesProbes.Boundary.borrowed
#print axioms JsProof.Test262.SpeciesProbes.Boundary.implicit_extra
#print axioms JsProof.Test262.SpeciesProbes.Boundary.unsupported_constructor
#print axioms JsProof.Test262.SpeciesProbes.Boundary.altered_symbol
#print axioms JsProof.Test262.SpeciesProbes.Boundary.member_call
#print axioms JsProof.Test262.SpeciesProbes.Boundary.reassigned
#print axioms JsProof.Test262.SpeciesProbes.Boundary.wrong_argument
#print axioms JsProof.Test262.SpeciesProbes.Boundary.open_comment
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_0
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_1
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_2
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_3
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_4
#print axioms JsProof.Test262.SpeciesProbes.Boundary.not_integer_literal_5
#print axioms JsProof.Test262.SpeciesProbes.Boundary.folded_count
#print axioms JsProof.Test262.SpeciesProbes.Boundary.signed_count
