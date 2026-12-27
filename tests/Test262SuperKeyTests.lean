import Test262SuperKey
import Test262Reflexivity

/-!
Small synthetic examples with an observable alternative prototype and
with malformed return positions. No official text is embedded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperKey
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.SuperRef.Change.Captured.fixed
#print axioms JsProof.Objects.SuperRef.Change.Captured.changed
#print axioms JsProof.Objects.SuperRef.Change.Captured.read
#print axioms JsProof.Objects.SuperRef.Change.Captured.evaluated
#print axioms JsProof.Objects.SuperRef.Change.Sets.written
#print axioms JsProof.Objects.SuperRef.Change.Captured.assigned
#print axioms JsProof.Objects.SuperRef.Change.Captured.binary
#print axioms JsProof.Objects.SuperRef.Change.Captured.updated
#print axioms JsProof.Test262.SuperKey.parse
#print axioms JsProof.Test262.SuperKey.Program.both
#print axioms JsProof.Test262.SuperKey.invoked
#print axioms JsProof.Test262.SuperKey.parent_iff
#print axioms JsProof.Test262.SuperKey.converted_iff
#print axioms JsProof.Test262.SuperKey.Site.Route.converts
#print axioms JsProof.Test262.SuperKey.moved_iff
#print axioms JsProof.Test262.SuperKey.get_iff
#print axioms JsProof.Test262.SuperKey.set_iff
#print axioms JsProof.Test262.SuperKey.executed_iff
#print axioms JsProof.Test262.SuperKey.traced
#print axioms JsProof.Test262.SuperKey.run_iff
#print axioms JsProof.Test262.SuperKey.Passed.redirected
#print axioms JsProof.Test262.SuperKey.check_iff
#print axioms JsProof.Test262.SuperKey.Passed.unique
#print axioms JsProof.Test262.SuperKey.pass
#print axioms JsProof.Test262.SuperKey.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def keySource (line : String) :=
  "var key={toString(){Object.setPrototypeOf(obj,proto2);return" ++ line ++ "'p';}};"

def data (expr expected : String) (line : String := " ") :=
  "var proto={p:7,};var proto2={p:-6,};var obj={__proto__:proto,m(){return " ++ expr ++ ";}};" ++
  keySource line ++ "assert.sameValue(obj.m()," ++ expected ++ ",'choice');"

def setter (expected : String) :=
  "var result;var proto={set p(v){result='left';},};var proto2={set p(v){result='right';},};" ++
  "var obj={__proto__:proto,m(){super[key]=41;}};" ++ keySource " " ++
  "obj.m();assert.sameValue(result,'" ++ expected ++ "');"

theorem read_old : accepted (data "super[key]" "7") = true := by kernel_rfl
theorem not_new : accepted (data "super[key]" "-6") = false := by kernel_rfl
theorem update : accepted (data "++super[key]" "8") = true := by kernel_rfl
theorem add : accepted (data "super[key]+=5" "12") = true := by kernel_rfl
theorem bad_add : accepted (data "super[key]+=5" "-1") = false := by kernel_rfl
theorem setter_old : accepted (setter "left") = true := by kernel_rfl
theorem setter_new : accepted (setter "right") = false := by kernel_rfl
theorem return_line : accepted (data "super[key]" "7" "/*\n*/") = false := by kernel_rfl
theorem expression_line : accepted (data "/*\n*/++super[key]" "8") = false := by kernel_rfl
theorem literal : Program.both ⟨str "a",str "b",.get,str "a"⟩ = true := by kernel_rfl
end JsProof.Test262.SuperKey
