import Test262Globals

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Properties.GlobalTests
open Values

private def checked (source : String) : Bool :=
  match Source.lexAll source with
  | .ok ts => match parse ts with
    | some ss => check (familyWithGlobals ss) ss
    | none => false
  | _ => false

private def binding (holder name : String) : String :=
  "verifyProperty(" ++ holder ++ ",'" ++ name ++
    "',{configurable:true,enumerable:false,writable:true});"

private def metadata (fn field expected : String) : String :=
  "verifyProperty(" ++ fn ++ ",'" ++ field ++ "',{value:" ++ expected ++
    ",configurable:true,enumerable:false,writable:false});"

theorem explicit_lengths :
    checked (metadata "Date" "length" "7") = true ∧
    checked (metadata "Date" "length" "0") = false ∧
    checked (metadata "Uint8ClampedArray" "length" "3") = true ∧
    checked (metadata "Iterator" "length" "0") = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem name_checks :
    checked (metadata "TypeError" "name" "'TypeError'") = true ∧
    checked (metadata "TypeError" "name" "'Error'") = false ∧
    checked (metadata "parseInt" "name" "'parseInt'") = true :=
  ⟨rfl,rfl,rfl⟩

theorem holder_checks :
    checked (binding "this" "Promise") = true ∧
    checked (binding "globalThis" "Map") = true ∧
    checked (binding "this" "Math") = false ∧
    checked (binding "this" "ShadowRealm") = false ∧
    checked (binding "this" "Infinity") = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem method_preservation :
    checked (binding "Reflect" "construct") = true ∧
    checked (metadata "Reflect.construct" "length" "2") = true ∧
    checked (metadata "Reflect.construct" "length" "3") = false ∧
    checked (metadata "Set.prototype.keys" "name" "'values'") = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem disjoint :
    checked (metadata "Math" "length" "0") = false ∧
    checked (binding "this" "apply") = false ∧
    checked (binding "this.Array" "name") = false ∧
    checked (metadata "SuppressedError" "length" "3") = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.Properties.GlobalTests

#print axioms JsProof.Test262.Properties.family_path_only
#print axioms JsProof.Test262.Properties.metadata_table
#print axioms JsProof.Test262.Properties.binding_table
#print axioms JsProof.Test262.Properties.nested_methods
#print axioms JsProof.Test262.Properties.direct_methods
#print axioms JsProof.Test262.Properties.GlobalTests.explicit_lengths
#print axioms JsProof.Test262.Properties.GlobalTests.name_checks
#print axioms JsProof.Test262.Properties.GlobalTests.holder_checks
#print axioms JsProof.Test262.Properties.GlobalTests.method_preservation
#print axioms JsProof.Test262.Properties.GlobalTests.disjoint
