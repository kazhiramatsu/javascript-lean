import Test262Delete
import Test262Reflexivity

/-!
Synthetic controls for mode, evaluation order, null bases and error
identity, including an early error before the poisoned key is evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
#print axioms JsProof.Objects.Deletion.remove_iff
#print axioms JsProof.Objects.Deletion.Removed.frame
#print axioms JsProof.Objects.Deletion.Removed.gone
#print axioms JsProof.Objects.Deletion.Removed.denied
#print axioms JsProof.Objects.Deletion.locked_status
#print axioms JsProof.Objects.Deletion.member_iff
#print axioms JsProof.Objects.Deletion.apply_iff
#print axioms JsProof.Objects.Deletion.run_iff
#print axioms JsProof.Objects.Deletion.no_get
#print axioms JsProof.Objects.Deletion.null_base
#print axioms JsProof.Objects.Deletion.index_before_null
#print axioms JsProof.Objects.Deletion.member_success
#print axioms JsProof.Objects.Deletion.inherited
#print axioms JsProof.Objects.Deletion.uninitialized
#print axioms JsProof.Objects.Deletion.computed_failure
#print axioms JsProof.Objects.Deletion.before_conversion
#print axioms JsProof.Objects.Deletion.normal_super
#print axioms JsProof.Test262.Delete.lexAll
#print axioms JsProof.Test262.Delete.parse
#print axioms JsProof.Test262.Delete.Program.both
#print axioms JsProof.Test262.Delete.constructed
#print axioms JsProof.Test262.Delete.uninitialized
#print axioms JsProof.Test262.Delete.no_this_before_key
#print axioms JsProof.Test262.Delete.null_result
#print axioms JsProof.Test262.Delete.parent_result
#print axioms JsProof.Test262.Delete.unbound_stops
#print axioms JsProof.Test262.Delete.initialized_stops
#print axioms JsProof.Test262.Delete.null_is_not_type
#print axioms JsProof.Test262.Delete.before_poison
#print axioms JsProof.Test262.Delete.reference_identity
#print axioms JsProof.Test262.Delete.run_iff
#print axioms JsProof.Test262.Delete.check_iff
#print axioms JsProof.Test262.Delete.Passed.unique
#print axioms JsProof.Test262.Delete.pass
#print axioms JsProof.Test262.Delete.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def ordinary (base index error : String) :=
  "var base=" ++ base ++ ";assert.throws(" ++ error ++ ",function(){delete base" ++ index ++ ";});"
def invoke (error body : String) := "assert.throws(" ++ error ++ ",()=>" ++ body ++ ");"
def staticCode := "class C{static m(){delete super.x;}}Object.setPrototypeOf(C,null);"
def before := "class Base{constructor(){throw new Test262Error('poison');}}" ++
  "class Derived extends Base{constructor(){delete super[(super(),0)];}}"
def bound := "class C extends Object{constructor(){super();delete super.x;}}"
def poisonCode := "var key={toString(){throw new Test262Error('conversion');}};" ++
  "var obj={m(){delete super[key];}};"
def instanceCode := "class X{method(){return this;}}class Y extends X{method(){delete super.method;}}" ++
  "const y=new Y();"

theorem member_null : accepted (ordinary "null" "[9]" "TypeError") = true := by kernel_rfl
theorem missing : accepted (invoke "TypeError" "{delete Object[5][2];}") = true := by kernel_rfl
theorem not_unresolved : accepted (ordinary "undefined" ".prop" "ReferenceError") = false := by kernel_rfl
theorem direct : accepted (instanceCode ++ invoke "ReferenceError" "{y.method();}") = true := by kernel_rfl
theorem changed_parent : accepted (staticCode ++ invoke "ReferenceError" "{C.m();}") = true := by kernel_rfl
theorem before_box : accepted (staticCode ++ invoke "TypeError" "{C.m();}") = false := by kernel_rfl
theorem skipped_conversion : accepted (poisonCode ++ invoke "ReferenceError" "obj.m()") = true := by kernel_rfl
theorem early_this : accepted (before ++ invoke "ReferenceError" "new Derived") = true := by kernel_rfl
theorem bound_this : accepted (bound ++ invoke "ReferenceError" "{new C();}") = true := by kernel_rfl
theorem trailing : accepted (ordinary "null" "[4]" "TypeError" ++ "throw 0;") = false := by kernel_rfl
end JsProof.Test262.Delete
