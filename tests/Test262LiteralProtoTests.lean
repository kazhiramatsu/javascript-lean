import Test262LiteralProto
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralProto.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def sample (name sep observed : String) : String :=
  "var obj={__proto__:null,__proto_:null,__proto:null,_proto__:null,proto__:null," ++
  name ++ ":null,__proto__(){},*__proto__(){},async __proto__(){},async" ++ sep ++
  "*__proto__(){},get __proto__(){return 6;},set __proto__(_){return 7;}};" ++
  "var desc=Object.getOwnPropertyDescriptor(obj,'__proto__');" ++
  "assert.sameValue(desc.get(),6);assert.sameValue(desc.set()," ++ observed ++ ");"

theorem paired : test (sample "['__proto__']" " " "7") = true := by kernel_rfl
theorem duplicate : test (sample "__proto__" " " "7") = false := by kernel_rfl
theorem linebreak : test (sample "['__proto__']" "\n" "7") = false := by kernel_rfl
theorem not_assigned : test (sample "['__proto__']" " " "0") = false := by kernel_rfl

def readOnly (expected : String) := "Object.defineProperty(Object.prototype,'prop'," ++
  "{value:0,writable:false,configurable:true});var obj={prop:1};assert(obj.hasOwnProperty('prop'));" ++
  "assert.sameValue(obj.prop," ++ expected ++ ");"

theorem own_value : test (readOnly "1") = true := by kernel_rfl
theorem parent_mismatch : test (readOnly "0") = false := by kernel_rfl

theorem no_inherited_call : test ("Object.defineProperty(Object.prototype,'__proto__'," ++
    "{set:function(){throw new Test262Error('stop');},});var proto={};var object={__proto__:proto};" ++
    "assert(!object.hasOwnProperty('__proto__'));assert.sameValue(Object.getPrototypeOf(object),proto);") =
    true := by kernel_rfl
theorem no_scalar_write :
    field initial GeneratorMeta.objectProto false proto (GeneratorMeta.num 99) = some initial := by kernel_rfl


end JsProof.Test262.LiteralProto.Tests

#print axioms JsProof.Test262.LiteralProto.V
#print axioms JsProof.Test262.LiteralProto.proto
#print axioms JsProof.Test262.LiteralProto.magic
#print axioms JsProof.Test262.LiteralProto.special
#print axioms JsProof.Test262.LiteralProto.link
#print axioms JsProof.Test262.LiteralProto.field
#print axioms JsProof.Test262.LiteralProto.linked
#print axioms JsProof.Test262.LiteralProto.link_frame
#print axioms JsProof.Test262.LiteralProto.definition
#print axioms JsProof.Test262.LiteralProto.shadows
#print axioms JsProof.Test262.LiteralProto.computed_is_own
#print axioms JsProof.Test262.LiteralProto.special_object
#print axioms JsProof.Test262.LiteralProto.special_null
#print axioms JsProof.Test262.LiteralProto.special_number
#print axioms JsProof.Test262.LiteralProto.inherited_readonly
#print axioms JsProof.Test262.LiteralProto.inherited_setter
#print axioms JsProof.Test262.LiteralProto.setter_preserves_getter
#print axioms JsProof.Test262.LiteralProto.getter_replaces_data
#print axioms JsProof.Test262.LiteralProto.Program
#print axioms JsProof.Test262.LiteralProto.Event
#print axioms JsProof.Test262.LiteralProto.Memory
#print axioms JsProof.Test262.LiteralProto.Store
#print axioms JsProof.Test262.LiteralProto.log
#print axioms JsProof.Test262.LiteralProto.legacyGet
#print axioms JsProof.Test262.LiteralProto.legacySet
#print axioms JsProof.Test262.LiteralProto.errorProto
#print axioms JsProof.Test262.LiteralProto.initial
#print axioms JsProof.Test262.LiteralProto.calls
#print axioms JsProof.Test262.LiteralProto.hooks
#print axioms JsProof.Test262.LiteralProto.define
#print axioms JsProof.Test262.LiteralProto.from_proposal
#print axioms JsProof.Test262.LiteralProto.inherited
#print axioms JsProof.Test262.LiteralProto.poisoned
#print axioms JsProof.Test262.LiteralProto.poison_live
#print axioms JsProof.Test262.LiteralProto.poison_fires
#print axioms JsProof.Test262.LiteralProto.method
#print axioms JsProof.Test262.LiteralProto.registered
#print axioms JsProof.Test262.LiteralProto.repeated
#print axioms JsProof.Test262.LiteralProto.keyFor
#print axioms JsProof.Test262.LiteralProto.call
#print axioms JsProof.Test262.LiteralProto.called
#print axioms JsProof.Test262.LiteralProto.descriptor
#print axioms JsProof.Test262.LiteralProto.descriptor_fresh
#print axioms JsProof.Test262.LiteralProto.Tokens
#print axioms JsProof.Test262.LiteralProto.lex
#print axioms JsProof.Test262.LiteralProto.Read.afterNoLine
#print axioms JsProof.Test262.LiteralProto.Read.method
#print axioms JsProof.Test262.LiteralProto.Read.asyncMethod
#print axioms JsProof.Test262.LiteralProto.Read.descCall
#print axioms JsProof.Test262.LiteralProto.Read.repeated
#print axioms JsProof.Test262.LiteralProto.Read.poisoning
#print axioms JsProof.Test262.LiteralProto.Read.readonly
#print axioms JsProof.Test262.LiteralProto.Read.setup
#print axioms JsProof.Test262.LiteralProto.parse
#print axioms JsProof.Test262.LiteralProto.Result
#print axioms JsProof.Test262.LiteralProto.shadow
#print axioms JsProof.Test262.LiteralProto.bypass
#print axioms JsProof.Test262.LiteralProto.direct
#print axioms JsProof.Test262.LiteralProto.execute
#print axioms JsProof.Test262.LiteralProto.run
#print axioms JsProof.Test262.LiteralProto.Runs
#print axioms JsProof.Test262.LiteralProto.run_iff
#print axioms JsProof.Test262.LiteralProto.bypassed
#print axioms JsProof.Test262.LiteralProto.from_calls
#print axioms JsProof.Test262.LiteralProto.succeeds
#print axioms JsProof.Test262.LiteralProto.check
#print axioms JsProof.Test262.LiteralProto.Effects
#print axioms JsProof.Test262.LiteralProto.succeeds_iff
#print axioms JsProof.Test262.LiteralProto.check_iff
#print axioms JsProof.Test262.LiteralProto.Pass
#print axioms JsProof.Test262.LiteralProto.pass_both
#print axioms JsProof.Test262.LiteralProto.replay
#print axioms JsProof.Test262.LiteralProto.observed_descriptor
#print axioms JsProof.Test262.LiteralProto.shadow_observed
#print axioms JsProof.Test262.LiteralProto.Tests.paired
#print axioms JsProof.Test262.LiteralProto.Tests.duplicate
#print axioms JsProof.Test262.LiteralProto.Tests.linebreak
#print axioms JsProof.Test262.LiteralProto.Tests.not_assigned
#print axioms JsProof.Test262.LiteralProto.Tests.own_value
#print axioms JsProof.Test262.LiteralProto.Tests.parent_mismatch
#print axioms JsProof.Test262.LiteralProto.Tests.no_inherited_call
#print axioms JsProof.Test262.LiteralProto.Tests.no_scalar_write
