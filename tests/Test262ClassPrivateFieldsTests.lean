import Test262ClassPrivateFields
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateFields.parse
#print axioms JsProof.Test262.ClassPrivateFields.Program.both
#print axioms JsProof.Test262.ClassPrivateFields.start_iff
#print axioms JsProof.Test262.ClassPrivateFields.caught_iff
#print axioms JsProof.Test262.ClassPrivateFields.Caught.constructor
#print axioms JsProof.Test262.ClassPrivateFields.conclude_iff
#print axioms JsProof.Test262.ClassPrivateFields.short
#print axioms JsProof.Test262.ClassPrivateFields.subsequent
#print axioms JsProof.Test262.ClassPrivateFields.follow_object
#print axioms JsProof.Test262.ClassPrivateFields.access_iff
#print axioms JsProof.Test262.ClassPrivateFields.ready
#print axioms JsProof.Test262.ClassPrivateFields.wrong
#print axioms JsProof.Test262.ClassPrivateFields.missing
#print axioms JsProof.Test262.ClassPrivateFields.nested_get
#print axioms JsProof.Test262.ClassPrivateFields.through
#print axioms JsProof.Test262.ClassPrivateFields.holder_value
#print axioms JsProof.Test262.ClassPrivateFields.step_iff
#print axioms JsProof.Test262.ClassPrivateFields.runs_iff
#print axioms JsProof.Test262.ClassPrivateFields.connected_iff
#print axioms JsProof.Test262.ClassPrivateFields.Ready.field
#print axioms JsProof.Test262.ClassPrivateFields.Ready.read
#print axioms JsProof.Test262.ClassPrivateFields.finish_iff
#print axioms JsProof.Test262.ClassPrivateFields.Filled.exact
#print axioms JsProof.Test262.ClassPrivateFields.Filled.read
#print axioms JsProof.Test262.ClassPrivateFields.Filled.public
#print axioms JsProof.Test262.ClassPrivateFields.divided_iff
#print axioms JsProof.Test262.ClassPrivateFields.Early.prior
#print axioms JsProof.Test262.ClassPrivateFields.captured_self
#print axioms JsProof.Test262.ClassPrivateFields.callback
#print axioms JsProof.Test262.ClassPrivateFields.unbranded
#print axioms JsProof.Test262.ClassPrivateFields.NoReceiver.abrupt
#print axioms JsProof.Test262.ClassPrivateFields.NoReceiver.capture
#print axioms JsProof.Test262.ClassPrivateFields.NoReceiver.names
#print axioms JsProof.Test262.ClassPrivateFields.stopped_iff
#print axioms JsProof.Test262.ClassPrivateFields.all_names_fail
#print axioms JsProof.Test262.ClassPrivateFields.run_iff
#print axioms JsProof.Test262.ClassPrivateFields.check_iff
#print axioms JsProof.Test262.ClassPrivateFields.Passed.unique
#print axioms JsProof.Test262.ClassPrivateFields.pass
#print axioms JsProof.Test262.ClassPrivateFields.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def assertion (expression wanted : String) :=
  "assert.sameValue(" ++ expression ++ "," ++ wanted ++ ");"

def error (body : String) :=
  "assert.throws(TypeError,function(){" ++ body ++ "},'type');"

def direct (punct tests : String) :=
  "class C{#m=17;static access(obj){return obj" ++ punct ++ "#m;}}" ++
    "let c=new C();" ++ tests

def nested (tail : String) :=
  "var C=class{#f='a';method(o){return o?.c.#f;}}\nlet c=new C();" ++ tail

def earlyCode (name : String) :=
  error ("class C{get #f(){throw new Test262Error();}[this." ++ name ++ "]='x';}")

def ratioCode (divisor publicValue privateValue : String) :=
  "class C{#m=28;['#m']=this.#m/" ++ divisor ++ ";checkPrivateField(){" ++
  assertion "this['#m']" publicValue ++ assertion "this.#m" privateValue ++
  "return 8;}}let c=new C();" ++ assertion "c.checkPrivateField()" "8"

theorem direct_value : accepted (direct "?." (assertion "C.access(c)" "17")) = true := by kernel_rfl
theorem no_receiver : accepted (direct "?." (assertion "C.access(undefined)" "undefined")) = true := by
  kernel_rfl
theorem no_brand : accepted (direct "?." (error "C.access({});")) = true := by kernel_rfl
theorem transfer : accepted (nested ("let o={c:c};" ++ assertion "c.method(o)" "'a'" ++
    "o={c:new Object()};" ++ error "c.method(o);")) = true := by kernel_rfl
theorem no_member : accepted (nested (error "c.method(c);")) = true := by kernel_rfl
theorem nested_null : accepted (nested (assertion "c.method(null)" "undefined")) = true := by kernel_rfl
theorem short_only_once : accepted (nested (assertion "c.method(c)" "undefined")) = false := by kernel_rfl
theorem unbound_holder : accepted (nested (error "c.method(o);")) = false := by kernel_rfl
theorem bad_binding : accepted (nested ("o={c:c};" ++ assertion "c.method(o)" "'a'")) = false := by
  kernel_rfl
theorem no_coercion : accepted (direct "?." (error "C.access(null);")) = false := by kernel_rfl
theorem split_chain : accepted (direct "? ." (error "C.access({});")) = false := by kernel_rfl
theorem no_ordinary : accepted (direct "." (error "C.access({});")) = false := by kernel_rfl
theorem checked_getter : accepted (earlyCode "#f") = true := by kernel_rfl
theorem wrong_getter : accepted (earlyCode "#m") = false := by kernel_rfl
theorem key_first : accepted ("const self=this;" ++
    error "class C{[self.#f]=false;#f=4;}") = true := by kernel_rfl
theorem closure_first : accepted (error "class C{#m(){throw new Test262Error();}[this.#m()]=3;}") =
    true := by kernel_rfl
theorem quotient : accepted (ratioCode "7" "4" "28") = true := by kernel_rfl
theorem nonintegral : accepted (ratioCode "3" "9" "28") = false := by kernel_rfl
theorem unchanged : accepted (ratioCode "7" "4" "4") = false := by kernel_rfl
theorem zero_divisor : accepted (ratioCode "0" "1" "28") = false := by kernel_rfl
end JsProof.Test262.ClassPrivateFields
