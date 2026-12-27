import Test262ClassFieldValue
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassFieldValue.parse
#print axioms JsProof.Test262.ClassFieldValue.Program.both
#print axioms JsProof.Test262.ClassFieldValue.parsed_scope
#print axioms JsProof.Test262.ClassFieldValue.inserted_iff
#print axioms JsProof.Test262.ClassFieldValue.inserted
#print axioms JsProof.Test262.ClassFieldValue.public_iff
#print axioms JsProof.Test262.ClassFieldValue.Public.kept
#print axioms JsProof.Test262.ClassFieldValue.function_arity
#print axioms JsProof.Test262.ClassFieldValue.metadata
#print axioms JsProof.Test262.ClassFieldValue.allocated
#print axioms JsProof.Test262.ClassFieldValue.ordinary
#print axioms JsProof.Test262.ClassFieldValue.invoke_iff
#print axioms JsProof.Test262.ClassFieldValue.call_iff
#print axioms JsProof.Test262.ClassFieldValue.lexical
#print axioms JsProof.Test262.ClassFieldValue.captured_write
#print axioms JsProof.Test262.ClassFieldValue.concat_iff
#print axioms JsProof.Test262.ClassFieldValue.evaluate_iff
#print axioms JsProof.Test262.ClassFieldValue.direct_eval
#print axioms JsProof.Test262.ClassFieldValue.write_iff
#print axioms JsProof.Test262.ClassFieldValue.Written.visible
#print axioms JsProof.Test262.ClassFieldValue.Written.private_slot
#print axioms JsProof.Test262.ClassFieldValue.item_iff
#print axioms JsProof.Test262.ClassFieldValue.install_iff
#print axioms JsProof.Test262.ClassFieldValue.make_iff
#print axioms JsProof.Test262.ClassFieldValue.prepare_iff
#print axioms JsProof.Test262.ClassFieldValue.first_iff
#print axioms JsProof.Test262.ClassFieldValue.projected_iff
#print axioms JsProof.Test262.ClassFieldValue.query_iff
#print axioms JsProof.Test262.ClassFieldValue.step_iff
#print axioms JsProof.Test262.ClassFieldValue.runAll_iff
#print axioms JsProof.Test262.ClassFieldValue.Written.preserve_other
#print axioms JsProof.Test262.ClassFieldValue.anonymous_field
#print axioms JsProof.Test262.ClassFieldValue.run_iff
#print axioms JsProof.Test262.ClassFieldValue.check_iff
#print axioms JsProof.Test262.ClassFieldValue.Passed.unique
#print axioms JsProof.Test262.ClassFieldValue.pass
#print axioms JsProof.Test262.ClassFieldValue.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def assertText (left expected : String) :=
  "assert.sameValue(" ++ left ++ "," ++ expected ++ ");"

def paired (params want : String) :=
  "class C{field=function(){};#field=(" ++ params ++ ")=>23;" ++
  "accessPrivateField(){return this.#field;}}let c=new C();" ++
  assertText "c.accessPrivateField().length" want ++
  assertText "c.field.name" "'field'"

def staticPair (name : String) :=
  "var C=class{static #field=()=>12;static field=function(x){return 8;};" ++
  "static accessPrivateField(){return this.#field;}};" ++
  assertText "C.accessPrivateField().name" name ++ assertText "C.field.length" "1"

def lexicalCase (result : String) :=
  "class C{static f=()=>this;}" ++ assertText "C.f()" result

def superCase (result : String) :=
  "class C{func=()=>{super.prop=2;}\nstatic staticFunc=()=>{super.staticProp=9;}}" ++
  "let c=new C();c.func();" ++ assertText "c.prop" "2" ++
  "C.staticFunc();" ++ assertText "C.staticProp" result

def evalCase (code result : String) :=
  "class C{static f='q';static g=this.f+'x';static h=eval('" ++ code ++ "')+'z';}" ++
  assertText "C.h" result

def overrideCase (result : String) :=
  "class C{static f='b';static f=this.f+'w';static g(){return 13;};static g=this.g();}" ++
  assertText "C.f" "'bw'" ++ assertText "C.g" result

theorem closure : accepted (paired "x,y,z" "3") = true := by kernel_rfl
theorem title : accepted (staticPair "'#field'") = true := by kernel_rfl
theorem self : accepted (lexicalCase "C") = true := by kernel_rfl
theorem inherited : accepted (superCase "9") = true := by kernel_rfl
theorem direct : accepted (evalCase "this.g" "'qxz'") = true := by kernel_rfl
theorem override : accepted (overrideCase "13") = true := by kernel_rfl
theorem duplicate : accepted (paired "a,a" "2") = false := by kernel_rfl
theorem wrong_count : accepted (paired "b,x" "1") = false := by kernel_rfl
theorem no_hash : accepted (staticPair "'field'") = false := by kernel_rfl
theorem other_receiver : accepted (lexicalCase "undefined") = false := by kernel_rfl
theorem different_bases : accepted (superCase "2") = false := by kernel_rfl
theorem other_eval : accepted (evalCase "this.g;this.f" "'qz'") = false := by kernel_rfl
theorem wrong_concat : accepted (evalCase "this.g" "'qz'") = false := by kernel_rfl
theorem wrong_call : accepted (overrideCase "12") = false := by kernel_rfl
theorem no_secret : accepted ("class C{f(){return this.#field;}}" ++
    assertText "C.g" "undefined") = false := by kernel_rfl
theorem duplicate_secret : accepted ("class C{#field=2;static #field=3;}" ++
    assertText "C.g" "undefined") = false := by kernel_rfl
theorem newline : accepted ("class C{static f=()\n=>this;}" ++ assertText "C.f()" "C") =
    false := by kernel_rfl
end JsProof.Test262.ClassFieldValue
