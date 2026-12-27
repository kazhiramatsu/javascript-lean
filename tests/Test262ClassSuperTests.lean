import Test262ClassSuper
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassSuper.parse
#print axioms JsProof.Test262.ClassSuper.Program.both
#print axioms JsProof.Test262.ClassSuper.instance_receiver
#print axioms JsProof.Test262.ClassSuper.static_receiver
#print axioms JsProof.Test262.ClassSuper.enter_iff
#print axioms JsProof.Test262.ClassSuper.body_iff
#print axioms JsProof.Test262.ClassSuper.Body.method_result
#print axioms JsProof.Test262.ClassSuper.call_child
#print axioms JsProof.Test262.ClassSuper.method_call
#print axioms JsProof.Test262.ClassSuper.accessor_get
#print axioms JsProof.Test262.ClassSuper.accessor_set
#print axioms JsProof.Test262.ClassSuper.setter_expression
#print axioms JsProof.Test262.ClassSuper.computed_key
#print axioms JsProof.Test262.ClassSuper.skipped
#print axioms JsProof.Test262.ClassSuper.early_iff
#print axioms JsProof.Test262.ClassSuper.setup_write
#print axioms JsProof.Test262.ClassSuper.after_iff
#print axioms JsProof.Test262.ClassSuper.After.lifecycle
#print axioms JsProof.Test262.ClassSuper.dispatch
#print axioms JsProof.Test262.ClassSuper.trial_iff
#print axioms JsProof.Test262.ClassSuper.run_iff
#print axioms JsProof.Test262.ClassSuper.check_iff
#print axioms JsProof.Test262.ClassSuper.Passed.unique
#print axioms JsProof.Test262.ClassSuper.pass
#print axioms JsProof.Test262.ClassSuper.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def outer (staticMember : Bool) (body target : String) : String :=
  let modif := if staticMember then "static " else ""
  "class B{" ++ modif ++ "method(){return 13;}" ++ modif ++
  "get x(){return 4;}} class C extends B{" ++ modif ++ body ++
  "} assert.sameValue(" ++ target ++ ");"

def trial (stat : Bool) (arg get meth want : String) : String :=
  let prop := if stat then "x" else "y"
  let receiver := if stat then "C" else "new C()"
  outer stat ("set " ++ prop ++ "(v){assert.sameValue(v," ++ arg ++
    ");assert.sameValue(super.x," ++ get ++ ");assert.sameValue(super.method()," ++ meth ++ ");}")
    (receiver ++ "." ++ prop ++ "=8," ++ want)

theorem setter_static : accepted (trial true "8" "4" "13" "8") = true := by kernel_rfl
theorem setter_instance : accepted (trial false "8" "4" "13" "8") = true := by kernel_rfl
theorem arg_wrong : accepted (trial true "9" "4" "13" "8") = false := by kernel_rfl
theorem get_wrong : accepted (trial false "8" "3" "13" "8") = false := by kernel_rfl
theorem call_wrong : accepted (trial true "8" "4" "14" "8") = false := by kernel_rfl
theorem result_wrong : accepted (trial false "8" "4" "13" "13") = false := by kernel_rfl

theorem method_inst : accepted (outer false
    "method(){assert.sameValue(super.x,4);return super.method();}" "new C().method(),13") =
    true := by kernel_rfl
theorem getter_static : accepted (outer true
    "get x(){assert.sameValue(super.x,4);return super.method();}" "C.x,13") = true := by kernel_rfl
theorem bad_return : accepted (outer true
    "get x(){assert.sameValue(super.x,4);return\nsuper.method();}" "C.x,13") = false := by kernel_rfl

def unbound (err : String) :=
  "class Derived extends Object{constructor(){super[super()];throw new Test262Error();}}" ++
  "assert.throws(" ++ err ++ ",function(){new Derived();},'skipped');"
theorem skip_key : accepted (unbound "ReferenceError") = true := by kernel_rfl
theorem bad_error : accepted (unbound "TypeError") = false := by kernel_rfl

def bound (seen count : String) :=
  "var calls=3;class B{} B.prototype.x=88;class C extends B{constructor(){super();calls++;" ++
  "assert.sameValue(super.x," ++ seen ++ ");}}new C;assert.sameValue(calls," ++ count ++ ");"
theorem bound_count : accepted (bound "88" "4") = true := by kernel_rfl
theorem stale_count : accepted (bound "88" "3") = false := by kernel_rfl
theorem wrong_base : accepted (bound "81" "4") = false := by kernel_rfl
end JsProof.Test262.ClassSuper
