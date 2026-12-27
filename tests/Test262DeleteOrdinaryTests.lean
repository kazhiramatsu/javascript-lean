import Test262DeleteOrdinary
import Test262Reflexivity

/-!
Synthetic tests for own data slots and accessors, array length, with
shadowing, receiver errors and mode distinctions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.DeleteOrdinary.lexAll
#print axioms JsProof.Test262.DeleteOrdinary.parse
#print axioms JsProof.Test262.DeleteOrdinary.Program.both
#print axioms JsProof.Test262.DeleteOrdinary.Program.sloppy
#print axioms JsProof.Test262.DeleteOrdinary.Program.strictOnly
#print axioms JsProof.Test262.DeleteOrdinary.setVar_iff
#print axioms JsProof.Test262.DeleteOrdinary.setup_iff
#print axioms JsProof.Test262.DeleteOrdinary.store_iff
#print axioms JsProof.Test262.DeleteOrdinary.unbound
#print axioms JsProof.Test262.DeleteOrdinary.selected

#print axioms JsProof.Test262.DeleteOrdinary.no_strict_name
#print axioms JsProof.Test262.DeleteOrdinary.placed_iff
#print axioms JsProof.Test262.DeleteOrdinary.all_queries
#print axioms JsProof.Test262.DeleteOrdinary.run_iff
#print axioms JsProof.Test262.DeleteOrdinary.check_iff
#print axioms JsProof.Test262.DeleteOrdinary.Passed.unique
#print axioms JsProof.Test262.DeleteOrdinary.pass
#print axioms JsProof.Test262.DeleteOrdinary.passBoth
#print axioms JsProof.Test262.DeleteOrdinary.passSloppy
#print axioms JsProof.Test262.DeleteOrdinary.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def same (x v : String) := "assert.sameValue(" ++ x ++ "," ++ v ++ ",'observed');"
def deleted (x v : String) := "var d=delete " ++ x ++ ";" ++ same "d" v
def raises (expected x : String) :=
  "assert.throws(" ++ expected ++ ",function(){delete " ++ x ++ ";});"
def array := "var a=[9,8];a.x=5;"
def fields (kind flag expected own : String) :=
  "var o={};" ++ (if kind == "get" then "var getter=function(){return 9;};" else "") ++
  "var desc={" ++ kind ++ ":" ++ (if kind == "get" then "getter" else "9") ++
  ",configurable:" ++ flag ++ ",};Object.defineProperty(o,'foo',desc);" ++
  deleted "o.foo" expected ++ same "o.hasOwnProperty('foo')" own
def inside (name expected : String) := "var o=new Object();o.x=8;var d;with(o){d=delete " ++
  name ++ ";}" ++ same "d" expected

theorem removable : accepted (fields "value" "true" "true" "false") Program.both = true := by kernel_rfl
theorem getter : accepted (fields "get" "true" "true" "false") Program.both = true := by kernel_rfl
theorem locked : accepted (fields "value" "false" "false" "true") Program.sloppy = true := by kernel_rfl
theorem false_success : accepted (fields "value" "false" "true" "false") Program.sloppy = false := by kernel_rfl
theorem length_held : accepted (array ++ deleted "a.length" "false" ++ same "a.length" "2")
    Program.sloppy = true := by kernel_rfl
theorem slot : accepted (array ++ deleted "a[0]" "true" ++ same "a[0]" "undefined" ++
    same "a.length" "2") Program.both = true := by kernel_rfl
theorem intact : accepted (array ++ deleted "a" "false" ++ same "Array.isArray(a)" "true")
    Program.sloppy = true := by kernel_rfl
theorem shadow_scope : accepted (inside "x" "true" ++ same "o.x" "undefined") Program.sloppy = true := by kernel_rfl
theorem object_scope : accepted (inside "o" "false" ++ same "typeof o" "'object'" ++ same "o.x" "8")
    Program.sloppy = true := by kernel_rfl
theorem absent : accepted (same "delete unresolvable" "true") Program.sloppy = true := by kernel_rfl
theorem missing_base : accepted (raises "ReferenceError" "unresolvable.x") Program.both = true := by kernel_rfl
theorem not_type : accepted (raises "TypeError" "unresolvable.x") Program.both = false := by kernel_rfl
theorem global_nan : accepted ("var global=this;" ++ raises "TypeError" "global.NaN") Program.strictOnly = true := by kernel_rfl
theorem math : accepted (raises "TypeError" "Math.LN2") Program.strictOnly = true := by kernel_rfl
theorem json : accepted (deleted "JSON.stringify" "true" ++ same "JSON.stringify" "undefined")
    Program.both = true := by kernel_rfl
theorem direct_eval : accepted ("var x=4;var d=eval('delete x');" ++ same "d" "false" ++ same "x" "4")
    Program.sloppy = true := by kernel_rfl
theorem eval_extra : accepted ("var x=4;var d=eval('delete x;true');" ++ same "d" "true")
    Program.sloppy = false := by kernel_rfl
theorem named : accepted ("var foo=function(){};" ++ deleted "foo" "false" ++ same "typeof foo" "'function'")
    Program.sloppy = true := by kernel_rfl
end JsProof.Test262.DeleteOrdinary
