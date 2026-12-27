import Test262ClassPrivateOrder
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateOrder.parse
#print axioms JsProof.Test262.ClassPrivateOrder.Program.both
#print axioms JsProof.Test262.ClassPrivateOrder.assign_iff
#print axioms JsProof.Test262.ClassPrivateOrder.uninitialized
#print axioms JsProof.Test262.ClassPrivateOrder.uninitialized_fresh
#print axioms JsProof.Test262.ClassPrivateOrder.getter_error
#print axioms JsProof.Test262.ClassPrivateOrder.missing
#print axioms JsProof.Test262.ClassPrivateOrder.missing_after
#print axioms JsProof.Test262.ClassPrivateOrder.stamped
#print axioms JsProof.Test262.ClassPrivateOrder.newly_present
#print axioms JsProof.Test262.ClassPrivateOrder.declarations_iff
#print axioms JsProof.Test262.ClassPrivateOrder.enter_iff
#print axioms JsProof.Test262.ClassPrivateOrder.setup_iff
#print axioms JsProof.Test262.ClassPrivateOrder.Enter.missing
#print axioms JsProof.Test262.ClassPrivateOrder.construct_iff
#print axioms JsProof.Test262.ClassPrivateOrder.adopt_iff
#print axioms JsProof.Test262.ClassPrivateOrder.Adopted.branded
#print axioms JsProof.Test262.ClassPrivateOrder.Adopted.derived
#print axioms JsProof.Test262.ClassPrivateOrder.extracted_iff
#print axioms JsProof.Test262.ClassPrivateOrder.getter_get
#print axioms JsProof.Test262.ClassPrivateOrder.preempts_every_getter
#print axioms JsProof.Test262.ClassPrivateOrder.getter_before_missing
#print axioms JsProof.Test262.ClassPrivateOrder.getter_installs
#print axioms JsProof.Test262.ClassPrivateOrder.stamp_witness
#print axioms JsProof.Test262.ClassPrivateOrder.perform_iff
#print axioms JsProof.Test262.ClassPrivateOrder.close_iff
#print axioms JsProof.Test262.ClassPrivateOrder.single_iff
#print axioms JsProof.Test262.ClassPrivateOrder.perform_absent
#print axioms JsProof.Test262.ClassPrivateOrder.data_read
#print axioms JsProof.Test262.ClassPrivateOrder.live
#print axioms JsProof.Test262.ClassPrivateOrder.first
#print axioms JsProof.Test262.ClassPrivateOrder.fetched
#print axioms JsProof.Test262.ClassPrivateOrder.live_close
#print axioms JsProof.Test262.ClassPrivateOrder.single_missing
#print axioms JsProof.Test262.ClassPrivateOrder.copied
#print axioms JsProof.Test262.ClassPrivateOrder.object_rest
#print axioms JsProof.Test262.ClassPrivateOrder.array_rest
#print axioms JsProof.Test262.ClassPrivateOrder.rest_iff
#print axioms JsProof.Test262.ClassPrivateOrder.rest_missing
#print axioms JsProof.Test262.ClassPrivateOrder.attempt_iff
#print axioms JsProof.Test262.ClassPrivateOrder.readback_iff
#print axioms JsProof.Test262.ClassPrivateOrder.observed_iff
#print axioms JsProof.Test262.ClassPrivateOrder.run_iff
#print axioms JsProof.Test262.ClassPrivateOrder.Passed.stamp
#print axioms JsProof.Test262.ClassPrivateOrder.Passed.single
#print axioms JsProof.Test262.ClassPrivateOrder.check_iff
#print axioms JsProof.Test262.ClassPrivateOrder.Passed.unique
#print axioms JsProof.Test262.ClassPrivateOrder.pass
#print axioms JsProof.Test262.ClassPrivateOrder.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false


def fn (name body : String) := "assert.throws(" ++ name ++ ",function(){" ++ body ++ ";},'caught');"
def method (body : String) := "class C{#field;m(){" ++ body ++ "}}"
def invoke := "C.prototype.m.call({})"
def wrong (body : String) := method body ++ fn "TypeError" invoke
def targetCode := "this.#field"
def pick (lhs rhs : String) := "({a:" ++ lhs ++ "}=" ++ rhs ++ ");"
def arrow (init operation : String) :=
  "var init=()=>" ++ init ++ ";var object={get a(){init();" ++ operation ++ "}};" ++
    pick targetCode "object"

def before (name : String) :=
  "class C extends class{}{#field;constructor(){" ++ arrow "super()" "" ++ "}}" ++ fn name "new C()"

theorem preempt : accepted (before "ReferenceError") = true := by kernel_rfl
theorem wrong_brand : accepted (before "TypeError") = false := by kernel_rfl

def fromGetter (sep name : String) :=
  method ("var object={get a(){throw" ++ sep ++ "new Test262Error();}};" ++ pick targetCode "object") ++
    fn name invoke

theorem accessor_failure : accepted (fromGetter " " "Test262Error") = true := by kernel_rfl
theorem lost_throw : accepted (fromGetter " " "TypeError") = false := by kernel_rfl
theorem invalid_throw : accepted (fromGetter "\n" "Test262Error") = false := by kernel_rfl

def withBrand (receiver expected : String) :=
  "class Base{constructor(o){return o;}}class C extends Base{#field;m(){" ++
  arrow ("new C(" ++ receiver ++ ")") "return 'updated';" ++
  "assert.sameValue(this.#field,'" ++ expected ++ "','readback');}}" ++ invoke ++ ";"

theorem stamp_effect : accepted (withBrand "this" "updated") = true := by kernel_rfl
theorem unexpected : accepted (withBrand "this" "initial") = false := by kernel_rfl
theorem different_receiver : accepted (withBrand "{}" "updated") = false := by kernel_rfl

theorem iterated : accepted (wrong ("for(" ++ targetCode ++ " of [38]);")) = true := by kernel_rfl
theorem enumerated : accepted (wrong ("for(" ++ targetCode ++ " in {a:13});")) = true := by kernel_rfl
theorem bracket : accepted (wrong ("[" ++ targetCode ++ "]=[90];")) = true := by kernel_rfl
theorem property : accepted (wrong (pick targetCode "{a:12}")) = true := by kernel_rfl
theorem drain : accepted (wrong ("[..." ++ targetCode ++ "]=[];")) = true := by kernel_rfl
theorem object_copy : accepted (wrong ("({..." ++ targetCode ++ "}={});")) = true := by kernel_rfl
theorem no_split : accepted (wrong ("[. . ." ++ targetCode ++ "]=[];")) = false := by kernel_rfl
theorem no_spacing : accepted (wrong (pick "this.# field" "{a:4}")) = false := by kernel_rfl
theorem unknown_key : accepted (wrong (pick "this.#other" "{a:6}")) = false := by kernel_rfl
theorem different_cause : accepted (method (pick targetCode "{a:3}") ++
    fn "ReferenceError" invoke) = false := by kernel_rfl
end JsProof.Test262.ClassPrivateOrder
