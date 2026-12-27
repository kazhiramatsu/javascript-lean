import Test262ClassStatic
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassStatic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassStatic.parse
#print axioms JsProof.Test262.ClassStatic.Program.both
#print axioms JsProof.Test262.ClassStatic.Program.arrays
#print axioms JsProof.Test262.ClassStatic.prepared
#print axioms JsProof.Test262.ClassStatic.preserved
#print axioms JsProof.Test262.ClassStatic.define_iff
#print axioms JsProof.Test262.ClassStatic.Defines.pure
#print axioms JsProof.Test262.ClassStatic.immutable
#print axioms JsProof.Test262.ClassStatic.forced
#print axioms JsProof.Test262.ClassStatic.attempt_iff
#print axioms JsProof.Test262.ClassStatic.locked_iff
#print axioms JsProof.Test262.ClassStatic.compare_iff
#print axioms JsProof.Test262.ClassStatic.compare_arrays
#print axioms JsProof.Test262.ClassStatic.Compared.ordinary
#print axioms JsProof.Test262.ClassStatic.observe_iff
#print axioms JsProof.Test262.ClassStatic.install_iff
#print axioms JsProof.Test262.ClassStatic.Installed.pure
#print axioms JsProof.Test262.ClassStatic.group_iff
#print axioms JsProof.Test262.ClassStatic.groups_iff
#print axioms JsProof.Test262.ClassStatic.run_iff
#print axioms JsProof.Test262.ClassStatic.check_iff
#print axioms JsProof.Test262.ClassStatic.Passed.unique
#print axioms JsProof.Test262.ClassStatic.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

#print axioms JsProof.Objects.ClassDefinition.conflict
#print axioms JsProof.Objects.ClassDefinition.locked
#print axioms JsProof.Objects.ClassDefinition.unlocked
#print axioms JsProof.Objects.ClassDefinition.replaced

def conflict (member : String) :=
  "assert.throws(TypeError,function(){class C{static " ++ member ++ "{}}});"

theorem method_locked : accepted (conflict "['prototype']()") = true := by kernel_rfl
theorem getter_locked : accepted (conflict "get ['prototype']()") = true := by kernel_rfl
theorem setter_locked : accepted (conflict "set ['prototype'](_)") = true := by kernel_rfl
theorem generator_locked : accepted (conflict "*['prototype']()") = true := by kernel_rfl
theorem changed_name : accepted (conflict "*['name']()") = false := by kernel_rfl

def fields (key : String) :=
  "var x='" ++ key ++ "';assert.throws(TypeError,function(){(0,class{static[x]=16;});});" ++
  "assert.throws(TypeError,function(){class C{static['prototype'];}});"

theorem fields_locked : accepted (fields "prototype") = true := by kernel_rfl
theorem fields_open : accepted (fields "length") = false := by kernel_rfl
theorem throws_wrong : accepted (fields "missing") = false := by kernel_rfl

def exampleSeries (ordering : Bool) (overrideName expected : String) :=
  let method := "{throw new Test262Error('bad');}"
  let finish := fun cls => "assert.compareArray(Object.getOwnPropertyNames(" ++ cls ++
    "),['length','name','prototype'])\n"
  let typeofCheck := fun cls => "assert.sameValue(typeof " ++ cls ++ ".name,'function');"
  let a := "class A{static method()" ++ method ++ " static name()" ++ method ++ "}"
  let b := "var attr='" ++ overrideName ++ "';class B{static [attr](){" ++
    "throw new Test262Error('not '+'called');}}"
  let c := if ordering then "class C{static get name()" ++ method ++ "}" else
    "var isDefined=false;class C{static get name(){if(isDefined){return 'ok';}" ++
    "throw new Test262Error('bad');}}isDefined=true;"
  let d := "class D{static set name(_)" ++ method ++ "}"
  let e := "class E{static *name()" ++ method ++ "}"
  if ordering then
    a ++ "assert.compareArray(Object.getOwnPropertyNames(A)," ++ expected ++ ")\n" ++
      b ++ finish "B" ++ c ++ finish "C" ++ d ++ finish "D" ++ e ++ finish "E"
  else
    a ++ typeofCheck "A" ++ b ++ typeofCheck "B" ++ c ++ "assert.sameValue(C.name,'" ++
      expected ++ "');" ++ d ++ "assert.sameValue(D.name,undefined);" ++ e ++ typeofCheck "E"

def orderedCheck (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any Program.arrays
  | _ => false

theorem by_value : accepted (exampleSeries false "name" "ok") = true := by kernel_rfl
theorem wrong_key : accepted (exampleSeries false "length" "ok") = false := by kernel_rfl
theorem wrong_result : accepted (exampleSeries false "name" "no") = false := by kernel_rfl

def correct := "['length','name','prototype','method']"
def wrong := "['name','length','prototype','method']"

theorem by_order : orderedCheck (exampleSeries true "name" correct) = true := by kernel_rfl
theorem wrong_order : orderedCheck (exampleSeries true "name" wrong) = false := by kernel_rfl
theorem no_helper : accepted (exampleSeries true "name" correct) = false := by kernel_rfl
theorem extra_helper : orderedCheck (exampleSeries false "name" "ok") = false := by kernel_rfl
end JsProof.Test262.ClassStatic
