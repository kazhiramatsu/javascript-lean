import Test262ClassPrivateMembers
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassPrivateMembers.parse
#print axioms JsProof.Test262.ClassPrivateMembers.Program.both
#print axioms JsProof.Test262.ClassPrivateMembers.observe_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Observed.get
#print axioms JsProof.Test262.ClassPrivateMembers.Observed.accessor
#print axioms JsProof.Test262.ClassPrivateMembers.Observed.lookup
#print axioms JsProof.Test262.ClassPrivateMembers.verified_iff
#print axioms JsProof.Test262.ClassPrivateMembers.invisible
#print axioms JsProof.Test262.ClassPrivateMembers.Verified.install
#print axioms JsProof.Test262.ClassPrivateMembers.Member.select_iff
#print axioms JsProof.Test262.ClassPrivateMembers.enter_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Installed.member
#print axioms JsProof.Test262.ClassPrivateMembers.field_preserves
#print axioms JsProof.Test262.ClassPrivateMembers.store_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Stored.set
#print axioms JsProof.Test262.ClassPrivateMembers.Stored.commit
#print axioms JsProof.Test262.ClassPrivateMembers.Stored.frame
#print axioms JsProof.Test262.ClassPrivateMembers.Stored.kept
#print axioms JsProof.Test262.ClassPrivateMembers.setter_iff
#print axioms JsProof.Test262.ClassPrivateMembers.ask_iff
#print axioms JsProof.Test262.ClassPrivateMembers.exercise_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Performed.kept
#print axioms JsProof.Test262.ClassPrivateMembers.Stored.readback
#print axioms JsProof.Test262.ClassPrivateMembers.finish_iff
#print axioms JsProof.Test262.ClassPrivateMembers.run_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Passed.retained
#print axioms JsProof.Test262.ClassPrivateMembers.Passed.written
#print axioms JsProof.Test262.ClassPrivateMembers.check_iff
#print axioms JsProof.Test262.ClassPrivateMembers.Passed.unique
#print axioms JsProof.Test262.ClassPrivateMembers.pass
#print axioms JsProof.Test262.ClassPrivateMembers.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def statement (expected call : String) :=
  "assert.sameValue(" ++ call ++ "," ++ expected ++ ");"

def own (value : String) := statement value "this.hasOwnProperty('#m')"
def includes (value : String) := statement value "'#m' in this"
def access (fn value : String) := statement value ("this.__lookup" ++ fn ++ "__('#m')")
def readName (value : String) := statement value "this['#m']"
def checkField (value : String) :=
  own "true" ++ includes "true" ++ readName value

def exampleProgram (start member fn checks expression expected space ending result : String) :=
  let name := "checkPrivate" ++ fn
  start ++ "{" ++ member ++ name ++ "(){" ++ checks ++ statement expected expression ++
    "return" ++ space ++ "5;}}" ++ ending ++ "let c=new C();" ++
    statement result ("c." ++ name ++ "()")

def withGetter (start checks ending : String) :=
  exampleProgram start "get #m(){return 'v';}" "Getter" checks "this.#m" "'v'" " " ending "5"

def assignment (member checks expected : String) :=
  exampleProgram "class C" member "Setter" (checks ++ "this.#m='s';") "this._v" expected " " "" "5"

def setterCode := "set #m(v){this._v=v;}"
def methodCase (value expression space result : String) :=
  exampleProgram "class C" "#m(){return 8;}['#m']=3;" "Method"
    (checkField value) expression "8" space "" result

theorem var_asi : accepted (withGetter "var C=class"
    (own "false" ++ includes "false" ++ access "Getter" "undefined") "\n") = true := by kernel_rfl
theorem absent : accepted (assignment setterCode
    (access "Setter" "undefined" ++ includes "false") "'s'") = true := by kernel_rfl
theorem present : accepted (assignment (setterCode ++ "['#m']=2;")
    (checkField "2" ++ access "Setter" "undefined") "'s'") = true := by kernel_rfl
theorem separate : accepted (methodCase "3" "this.#m()" " " "5") = true := by kernel_rfl
theorem hidden : accepted (withGetter "class C" (readName "undefined") "") = true := by kernel_rfl
theorem not_field : accepted (methodCase "8" "this.#m()" " " "5") = false := by kernel_rfl
theorem no_call : accepted (methodCase "3" "this.#m" " " "5") = false := by kernel_rfl
theorem bad_return : accepted (methodCase "3" "this.#m()" "\n" "5") = false := by kernel_rfl
theorem bad_result : accepted (methodCase "3" "this.#m()" " " "6") = false := by kernel_rfl
theorem no_asi : accepted (withGetter "var C=class" (own "false") "") = false := by kernel_rfl
theorem no_own : accepted (withGetter "class C" (own "true") "") = false := by kernel_rfl
theorem no_inherited : accepted (withGetter "class C" (includes "true") "") = false := by kernel_rfl
theorem hidden_getter : accepted (withGetter "class C" (access "Getter" "null") "") = false := by kernel_rfl
theorem no_backing : accepted (assignment setterCode (own "false") "'x'") = false := by kernel_rfl
theorem split : accepted (assignment "set # m(v){this._v=v;}" (own "false") "'s'") = false := by kernel_rfl
end JsProof.Test262.ClassPrivateMembers
