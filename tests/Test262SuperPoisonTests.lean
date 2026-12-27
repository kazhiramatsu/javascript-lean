import Test262SuperPoison
import Test262Reflexivity

/-!
Small synthetic positive and negative controls in both intrinsic layouts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperPoison
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.DefaultDerived.returned_iff
#print axioms JsProof.DefaultDerived.rejected
#print axioms JsProof.DefaultDerived.elements_error
#print axioms JsProof.Test262.SuperPoison.parse
#print axioms JsProof.Test262.SuperPoison.Program.both
#print axioms JsProof.Test262.SuperPoison.installed
#print axioms JsProof.Test262.SuperPoison.defined
#print axioms JsProof.Test262.SuperPoison.active_get
#print axioms JsProof.Test262.SuperPoison.active_set
#print axioms JsProof.Test262.SuperPoison.methods_installed
#print axioms JsProof.Test262.SuperPoison.inherited_constructor
#print axioms JsProof.Test262.SuperPoison.described
#print axioms JsProof.Test262.SuperPoison.method_iff
#print axioms JsProof.Test262.SuperPoison.parent_and_target
#print axioms JsProof.Test262.SuperPoison.array_iff
#print axioms JsProof.Test262.SuperPoison.ArrayPass.allocated
#print axioms JsProof.Test262.SuperPoison.run_iff
#print axioms JsProof.Test262.SuperPoison.layout_iff
#print axioms JsProof.Test262.SuperPoison.check_iff
#print axioms JsProof.Test262.SuperPoison.pass
#print axioms JsProof.Test262.SuperPoison.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def setup (line : String) :=
  "Object.defineProperty(Object.prototype,'__proto__',{get:function(){throw" ++ line ++
  "new Test262Error('unexpected access');},});"

def array (length expected : String) :=
  "class A extends Array{}assert.sameValue(new A(" ++ length ++ ").length," ++ expected ++ ");"

def method (field tag : String) :=
  "var obj={superExpression(){return super['" ++ field ++ "'.toLowerCase()];}," ++
  "superIdentifierName(){return super.toString();},};assert.sameValue(obj.superExpression(),Object);" ++
  "assert.sameValue(obj.superIdentifierName(),'" ++ tag ++ "');"

theorem length : accepted (setup " " ++ array "4" "4") = true := by kernel_rfl
theorem wrong_length : accepted (setup " " ++ array "4" "3") = false := by kernel_rfl
theorem zero_length : accepted (setup " " ++ array "0" "0") = true := by kernel_rfl
theorem line_break : accepted (setup "/*\n*/" ++ array "4" "4") = false := by kernel_rfl
theorem method_read : accepted (setup " " ++ method "Constructor" "[object Object]") = true := by kernel_rfl
theorem tag_mismatch : accepted (setup " " ++ method "CONSTRUCTOR" "[object Array]") = false := by kernel_rfl
theorem accessor : accepted (setup " " ++ method "__proto__" "[object Object]") = false := by kernel_rfl
theorem non_ascii : accepted (setup " " ++ method "Conſtructor" "[object Object]") = false := by kernel_rfl
def setter :=
  "Object.defineProperty(Object.prototype,'__proto__',{set:function(){throw new Test262Error('assignment');}});"

theorem declared : accepted (setter ++ array "2" "2") = true := by kernel_rfl
theorem expressed : accepted (setter ++
    "var A=class extends Array{};assert.sameValue(new A(5).length,5);") = true := by kernel_rfl
theorem unsafe_length : accepted (setter ++ array "4294967296" "4294967296") = false := by kernel_rfl
end JsProof.Test262.SuperPoison
