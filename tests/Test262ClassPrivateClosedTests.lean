import Test262ClassPrivateClosed
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateClosed.parse
#print axioms JsProof.Test262.ClassPrivateClosed.Program.check
#print axioms JsProof.Test262.ClassPrivateClosed.prevent
#print axioms JsProof.Test262.ClassPrivateClosed.public_blocked
#print axioms JsProof.Test262.ClassPrivateClosed.private_permitted
#print axioms JsProof.Test262.ClassPrivateClosed.private_duplicate
#print axioms JsProof.Test262.ClassPrivateClosed.private_after_prevent
#print axioms JsProof.Test262.ClassPrivateClosed.update_iff
#print axioms JsProof.Test262.ClassPrivateClosed.capped
#print axioms JsProof.Test262.ClassPrivateClosed.selected
#print axioms JsProof.Test262.ClassPrivateClosed.construct_iff
#print axioms JsProof.Test262.ClassPrivateClosed.resolves
#print axioms JsProof.Test262.ClassPrivateClosed.observed_iff
#print axioms JsProof.Test262.ClassPrivateClosed.run_iff
#print axioms JsProof.Test262.ClassPrivateClosed.check_iff
#print axioms JsProof.Test262.ClassPrivateClosed.diagnostic

def diagnosed (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.check noThrow)
  | _ => false

def parentOf (s : Style) :=
  "class " ++ s.base ++ "{constructor(" ++ s.param ++ "){" ++
  (match s with
    | .inherited => "if(seal)Object.preventExtensions(this);"
    | .returned => "return obj;") ++ "}}"

def childOf (s : Style) (cls field after : String) :=
  "class " ++ cls ++ " extends " ++ s.base ++ "{" ++ field ++ "constructor(" ++ s.param ++
    "){super(" ++ s.param ++ ");" ++ after ++ "}"

def expose (s : Style) (head slot : String) :=
  (match s with
  | .inherited => head ++ "{return this."
  | .returned => "static val(obj){return obj.") ++ "#" ++ slot ++ ";}}"

def observation (s : Style) (cls bind method expected : String) :=
  let access := match s with
    | .inherited => bind ++ "." ++ method
    | .returned => cls ++ ".val(" ++ bind ++ ")"
  let sample := match s with | .inherited => "false" | .returned => "{}"
  let closed := match s with | .inherited => "true" | .returned => "Object.preventExtensions({})"
  "const " ++ bind ++ "=new " ++ cls ++ "(" ++ sample ++ ");" ++
  "assert.sameValue(" ++ access ++ "," ++ expected ++ ");" ++
  "assert.throws(TypeError,function(){new " ++ cls ++ "(" ++ closed ++ ");});"

def prefixTrial (s : Style) (field expected : String) :=
  let cls := "ClassWithPrivateField"
  parentOf s ++ childOf s cls field "this.#val=7;" ++ expose s "val()" "val" ++
    observation s cls "t" "val()" expected

def later (s : Style) (space : String) :=
  let m := "ClassWithPrivateMethod"
  let a := "ClassWithPrivateAccessor"
  childOf s m "" "" ++ "#privateMethod(){return 9;};" ++ expose s "publicMethod()" "privateMethod()" ++
  observation s m "m" "publicMethod()" "9" ++
  childOf s a "" "" ++ "get #privateAccessor(){return" ++ space ++ "5;};" ++
  expose s "get publicAccessor()" "privateAccessor" ++ observation s a "a" "publicAccessor" "5"

def rest :=
  "class TestNonExtensibleData{#g=(Object.preventExtensions(this),'q');}" ++
  "assert.throws(TypeError,function(){new TestNonExtensibleData();});" ++
  "assert.throws(TypeError,function(){class TestNonExtensibleStaticData{static #g=" ++
  "(Object.preventExtensions(TestNonExtensibleStaticData),'p');}});"

theorem inherited : diagnosed (prefixTrial .inherited "#val;" "7") = true := by kernel_rfl
theorem returned : diagnosed (prefixTrial .returned "#val;" "7") = true := by kernel_rfl
theorem early_failure : diagnosed (prefixTrial .returned "#val;" "8") = false := by kernel_rfl
theorem split_private : diagnosed (prefixTrial .inherited "# val;" "7") = false := by kernel_rfl
theorem residue : diagnosed (prefixTrial .returned "#val;" "7" ++ "void 0;") = false := by kernel_rfl
theorem tail_read : diagnosed (prefixTrial .returned "#val;" "7" ++
  later .returned " ") = true := by kernel_rfl
theorem extra : diagnosed (prefixTrial .inherited "#val;" "7" ++
  later .inherited " " ++ rest) = true := by kernel_rfl
theorem bad_return : diagnosed (prefixTrial .inherited "#val;" "7" ++
  later .inherited "\n" ++ rest) = false := by kernel_rfl
theorem missing_braces : diagnosed (prefixTrial .inherited "#val;" "7" ++
  later .inherited " " ++ rest ++ "}") = false := by kernel_rfl
theorem wrong_diagnostic : (Program.mk .returned ⟨8,8⟩ .done).check "TypeError" = false :=
  by kernel_rfl
end JsProof.Test262.ClassPrivateClosed
