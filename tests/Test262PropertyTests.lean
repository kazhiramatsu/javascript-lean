import Test262PropertyResults
import Test262Methods

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Properties.Tests
open Values

private def parses (body : String) : Bool :=
  match Source.lexAll body with
  | .ok ts => (parse ts).isSome
  | .error _ => false

private def passes (table : Table) (body : String) : Bool :=
  match Source.lexAll body with
  | .ok ts => match parse ts with
    | some ss => check table ss
    | none => false
  | .error _ => false

private def attrs := "writable:false,enumerable:false,configurable:true"
private def verify (target prop fields : String) :=
  "verifyProperty(" ++ target ++ ",'" ++ prop ++ "',{" ++ fields ++ "});"

private def lengthTest (target n : String) :=
  verify target "length" ("value:" ++ n ++ "," ++ attrs)

theorem required_parameters :
    passes reflect (lengthTest "Reflect.get" "2") = true ∧
    passes reflect (lengthTest "Reflect.get" "3") = false ∧
    passes reflect (lengthTest "Reflect.construct" "3") = false :=
  ⟨rfl,rfl,rfl⟩

theorem method_attributes :
    passes reflect (verify "Reflect" "get" "writable:true,enumerable:false,configurable:true") = true ∧
    passes reflect (verify "Reflect" "get" attrs) = false ∧
    passes reflect (verify "Reflect" "get" "writable:true,enumerable:true,configurable:true") = false ∧
    passes reflect (verify "Reflect" "get" "writable:true,enumerable:false,configurable:false") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem method_identity :
    passes reflect (verify "Reflect" "set" "value:'set',writable:true,enumerable:false,configurable:true")
      = false := rfl

theorem different_names :
    passes reflect (verify "Reflect['set']" "name" ("value:'set'," ++ attrs ++ ",")) = true ∧
    passes reflect (verify "Reflect.set" "name" ("value:'get'," ++ attrs)) = false :=
  ⟨rfl,rfl⟩

theorem unbound :
    passes reflect (lengthTest "Object.get" "2") = false ∧
    passes reflect (lengthTest "Reflect.unknown" "2") = false ∧
    passes reflect (lengthTest "Reflect.prototype.get" "2") = false :=
  ⟨rfl,rfl,rfl⟩

-- Synthetic rows exercise nested paths, aliasing and zero-arity methods.
private def demo : Method := ⟨["Demo","prototype"],"alias","unlikelyValue",0⟩

theorem nested_alias :
    passes [demo] (verify "Demo.prototype.alias" "name" ("value:'unlikelyValue'," ++ attrs)) = true ∧
    passes [demo] (verify "Demo.prototype.alias" "name" ("value:'alias'," ++ attrs)) = false ∧
    passes [demo] (lengthTest "Demo.prototype.alias" "0") = true :=
  ⟨rfl,rfl,rfl⟩

theorem utf16_name :
    passes [{ demo with name := "é😀" }]
      (verify "Demo.prototype.alias" "name" ("value:'\\u00e9\\uD83D\\uDE00'," ++ attrs)) = true ∧
    passes [{ demo with name := "é😀" }]
      (verify "Demo.prototype.alias" "name" ("value:'\\u00e9\\uD83D'," ++ attrs)) = false :=
  ⟨rfl,rfl⟩

theorem ambiguous :
    passes [demo,demo] (lengthTest "Demo.prototype.alias" "0") = false ∧
    passes [demo,{ demo with length := 1 }] (lengthTest "Demo.prototype.alias" "1") = false :=
  ⟨rfl,rfl⟩

theorem unsafe_arity :
    passes [{ demo with length := 9007199254740993 }]
      (lengthTest "Demo.prototype.alias" "9007199254740992") = false ∧
    parses (lengthTest "Demo.prototype.alias" "9007199254740993") = false :=
  ⟨rfl,rfl⟩

theorem field_order :
    passes reflect (verify "Reflect.get" "length"
      "configurable:true,writable:false,'enumerable':false,value:2") = true ∧
    passes reflect (verify "Reflect" "set"
      "'enumerable':false,configurable:true,writable:true,") = true ∧
    parses (verify "Reflect.set" "name" ("'wri\\u0074able':false," ++ attrs)) = false ∧
    parses (verify "Reflect.set" "name" ("'value':'set',value:'set'," ++ attrs)) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem malformed :
    parses (verify "Reflect.get" "name" ("value:'get',value:'wrong'," ++ attrs)) = false ∧
    parses (verify "Reflect.get" "name" ("get:f," ++ attrs)) = false ∧
    parses (verify "Reflect.get" "name" ("__proto__:null," ++ attrs)) = false ∧
    parses (verify "Reflect.get" "name" "writable:false,configurable:true") = false ∧
    parses (verify "Reflect[call()]" "name" attrs) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem full_source :
    parses (lengthTest "Reflect.get" "2" ++ lengthTest "Reflect.get" "2") = false ∧
    parses ("0;" ++ lengthTest "Reflect.get" "2") = false ∧
    parses (lengthTest "Reflect.get" "2" ++ "throw 1;") = false ∧
    parses "verifyProperty(Reflect,'get',{}, {restore:true});" = false ∧
    parses "" = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.Properties.Tests

#print axioms JsProof.Test262.Properties.same_iff
#print axioms JsProof.Test262.Properties.hidden
#print axioms JsProof.Test262.Properties.delete_present
#print axioms JsProof.Test262.Properties.write_probe
#print axioms JsProof.Test262.Properties.probed
#print axioms JsProof.Test262.Properties.lookup_path_only
#print axioms JsProof.Test262.Properties.lookup_site
#print axioms JsProof.Test262.Properties.Site.distinct
#print axioms JsProof.Test262.Properties.Statement.expects_iff
#print axioms JsProof.Test262.Properties.Statement.identity_irrelevant
#print axioms JsProof.Test262.Properties.executes
#print axioms JsProof.Test262.Properties.Statement.check_iff
#print axioms JsProof.Test262.Properties.Executes.realized
#print axioms JsProof.Test262.Properties.completes_iff
#print axioms JsProof.Test262.Properties.pass
#print axioms JsProof.Test262.Properties.Tests.required_parameters
#print axioms JsProof.Test262.Properties.Tests.method_attributes
#print axioms JsProof.Test262.Properties.Tests.method_identity
#print axioms JsProof.Test262.Properties.Tests.different_names
#print axioms JsProof.Test262.Properties.Tests.unbound
#print axioms JsProof.Test262.Properties.Tests.nested_alias
#print axioms JsProof.Test262.Properties.Tests.utf16_name
#print axioms JsProof.Test262.Properties.Tests.ambiguous
#print axioms JsProof.Test262.Properties.Tests.unsafe_arity
#print axioms JsProof.Test262.Properties.Tests.field_order
#print axioms JsProof.Test262.Properties.Tests.malformed
#print axioms JsProof.Test262.Properties.Tests.full_source
#print axioms JsProof.Test262.Properties.WriteProbe.deterministic
#print axioms JsProof.Test262.Properties.Probed.deterministic
#print axioms JsProof.Test262.Properties.Probed.absent
#print axioms JsProof.Test262.Properties.Executes.outcome
#print axioms JsProof.Test262.Properties.Pass.outcome
#print axioms JsProof.Test262.Properties.standard
#print axioms JsProof.Test262.Properties.family
