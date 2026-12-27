import Test262ClassShape
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassShape.protected_slot
#print axioms JsProof.Test262.ClassShape.inherited_throws
#print axioms JsProof.Test262.ClassShape.block_iff
#print axioms JsProof.Test262.ClassShape.parse
#print axioms JsProof.Test262.ClassShape.Program.both
#print axioms JsProof.Test262.ClassShape.resolve_iff
#print axioms JsProof.Test262.ClassShape.place_iff
#print axioms JsProof.Test262.ClassShape.install_iff
#print axioms JsProof.Test262.ClassShape.Placed.installs
#print axioms JsProof.Test262.ClassShape.Installed.count
#print axioms JsProof.Test262.ClassShape.parent_iff
#print axioms JsProof.Test262.ClassShape.ready_iff
#print axioms JsProof.Test262.ClassShape.Ready.count
#print axioms JsProof.Test262.ClassShape.visible
#print axioms JsProof.Test262.ClassShape.hidden
#print axioms JsProof.Test262.ClassShape.read_iff
#print axioms JsProof.Test262.ClassShape.invoke_iff
#print axioms JsProof.Test262.ClassShape.reads_iff
#print axioms JsProof.Test262.ClassShape.setter_iff
#print axioms JsProof.Test262.ClassShape.Assigned.set
#print axioms JsProof.Test262.ClassShape.Assigned.effect
#print axioms JsProof.Test262.ClassShape.receiver_iff
#print axioms JsProof.Test262.ClassShape.reference_iff
#print axioms JsProof.Test262.ClassShape.snapshot_iff
#print axioms JsProof.Test262.ClassShape.inspect_iff
#print axioms JsProof.Test262.ClassShape.inspect_own_iff
#print axioms JsProof.Test262.ClassShape.restricted
#print axioms JsProof.Test262.ClassShape.test_iff
#print axioms JsProof.Test262.ClassShape.observe_iff
#print axioms JsProof.Test262.ClassShape.executed_iff
#print axioms JsProof.Test262.ClassShape.run_iff
#print axioms JsProof.Test262.ClassShape.check_iff
#print axioms JsProof.Test262.ClassShape.Passed.unique
#print axioms JsProof.Test262.ClassShape.pass
#print axioms JsProof.Test262.ClassShape.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false


def typed (term kind : String) :=
  "assert.sameValue(typeof " ++ term ++ ",'" ++ kind ++ "');"
def same (term value : String) := "assert.sameValue(" ++ term ++ "," ++ value ++ ",'result');"

def expression (outer inner : String) :=
  "var A=class B{static method(){}* [3](){};};" ++ typed "A" outer ++ typed "B" inner ++
  typed "A.prototype[3]" "function" ++ typed "A.method" "function"

theorem local_name : accepted (expression "function" "undefined") = true := by kernel_rfl
theorem escaped : accepted (expression "function" "function") = false := by kernel_rfl
theorem absent_outer : accepted (expression "undefined" "undefined") = false := by kernel_rfl

def child (parent : String) :=
  "class A{}class B extends " ++ parent ++ "{constructor(){super();}method(){}}" ++
    typed "B" "function" ++ typed "B.prototype.method" "function"

theorem heritage : accepted (child "A") = true := by kernel_rfl
theorem invalid_heritage : accepted (child "B") = false := by kernel_rfl
theorem line_break : accepted ("class A{}var B=class extends A{}\n" ++
    typed "B" "function") = true := by kernel_rfl
theorem bad_asi : accepted ("class A{}var B=class extends A{}" ++
    typed "B" "function") = false := by kernel_rfl
theorem duplicate_ctor : accepted ("class A{constructor(){}constructor(){}}" ++
    typed "A" "function") = false := by kernel_rfl
theorem invalid_super : accepted ("class A{constructor(){super();}}" ++
    typed "A" "function") = false := by kernel_rfl

def readMethods (old : String) :=
  "class C{eval(){return 5;}arguments(){return 7;}static eval(){return 9;}};" ++
    same "new C().eval()" "5" ++ same "new C().arguments()" "7" ++ same "C.eval()" old

theorem method_values : accepted (readMethods "9") = true := by kernel_rfl
theorem confused_static : accepted (readMethods "5") = false := by kernel_rfl
theorem unexpected_newline : accepted ("class C{eval(){return\n4;}}" ++
    same "new C().eval()" "4") = false := by kernel_rfl
theorem declared : accepted ("class A{constructor(){}[7](){}}" ++
    typed "A.prototype[7]" "function") = true := by kernel_rfl
theorem missing : accepted ("class A{[7](){}}" ++
    typed "A.prototype[6]" "function") = false := by kernel_rfl
theorem static_only : accepted ("class A{static method(){}}" ++
    typed "A.prototype.method" "function") = false := by kernel_rfl

def accessor (setter last : String) :=
  "var x=6;class C{get eval(){return 1;}set eval(v){" ++ setter ++
  "}static set arguments(v){x=v;}static get arguments(){return 2;}};" ++
  "new C().eval=3;" ++ same "x" "3" ++ same "new C().eval" "1" ++
  "C.arguments=4;" ++ same "x" last ++ same "C.arguments" "2"

theorem both_orders : accepted (accessor "x=v;" "4") = true := by kernel_rfl
theorem ignored_assignment : accepted (accessor "" "4") = false := by kernel_rfl
theorem stale_assignment : accepted (accessor "x=v;" "3") = false := by kernel_rfl
theorem unbound_slot : accepted ("class C{set eval(v){x=v;}}new C().eval=8;" ++
    same "x" "8") = false := by kernel_rfl
theorem shadowed_slot : accepted ("var x=6;class C{set eval(x){x=v;}}new C().eval=8;" ++
    same "x" "8") = false := by kernel_rfl
theorem missing_setter : accepted ("var x=6;class C{get eval(){}}new C().eval=8;" ++
    same "x" "6") = false := by kernel_rfl

def descriptor (read b : String) :=
  "class Class{method(){}set accessor(x){}" ++ read ++ "};var instance=new Class;" ++
  "var accessor=Object.getOwnPropertyDescriptor(Class.prototype,'accessor');" ++
    same "instance.method.hasOwnProperty('arguments')" "false" ++
    same "accessor.get.hasOwnProperty('caller')" "false" ++
    same "accessor.set.hasOwnProperty('arguments')" b

theorem separated : accepted (descriptor "get accessor(){}" "false") = true := by kernel_rfl
theorem no_getter : accepted (descriptor "" "false") = false := by kernel_rfl
theorem inherited_only : accepted (descriptor "get accessor(){}" "true") = false := by kernel_rfl
def raises (name body : String) := "assert.throws(" ++ name ++ ",function(){" ++ body ++ ";});"
def probe := descriptor "get accessor(){}" "false"

theorem inherited_read_write : accepted (probe ++
    raises "TypeError" "return accessor.set.caller" ++
    raises "TypeError" "instance.method.arguments={}" ++
    raises "TypeError" "accessor.get.caller={}") = true := by kernel_rfl
theorem return_asi : accepted (probe ++
    raises "TypeError" "return\ninstance.method.caller") = false := by kernel_rfl
theorem wrong_error : accepted (probe ++
    raises "ReferenceError" "return accessor.get.caller") = false := by kernel_rfl
theorem unrelated_property : accepted (probe ++
    raises "TypeError" "return accessor.get.length") = false := by kernel_rfl
end JsProof.Test262.ClassShape
