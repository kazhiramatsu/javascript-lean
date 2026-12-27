import Test262DeleteScript
import Test262Reflexivity

/-!
Synthetic controls with independent input values for assertion checking,
short-circuit order, binding deletion, key conversion and aliasing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
#print axioms JsProof.Test262.DeleteScript.parse
#print axioms JsProof.Test262.DeleteScript.Program.both
#print axioms JsProof.Test262.DeleteScript.Program.sloppy
#print axioms JsProof.Test262.DeleteScript.setup_iff
#print axioms JsProof.Test262.DeleteScript.call_effect
#print axioms JsProof.Test262.DeleteScript.construct_prototype
#print axioms JsProof.Test262.DeleteScript.removed_iff
#print axioms JsProof.Test262.DeleteScript.value_returns_true
#print axioms JsProof.Test262.DeleteScript.call_before_delete
#print axioms JsProof.Test262.DeleteScript.skip_right
#print axioms JsProof.Test262.DeleteScript.take_right
#print axioms JsProof.Test262.DeleteScript.written_iff
#print axioms JsProof.Test262.DeleteScript.caught_iff
#print axioms JsProof.Test262.DeleteScript.step_iff
#print axioms JsProof.Test262.DeleteScript.steps_iff
#print axioms JsProof.Test262.DeleteScript.run_iff
#print axioms JsProof.Test262.DeleteScript.Passed.legal
#print axioms JsProof.Test262.DeleteScript.check_iff
#print axioms JsProof.Test262.DeleteScript.Passed.unique
#print axioms JsProof.Test262.DeleteScript.pass
#print axioms JsProof.Test262.DeleteScript.passBoth
#print axioms JsProof.Test262.DeleteScript.passSloppy
#print axioms JsProof.Test262.DeleteScript.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def test (code result : String) :=
  "if(" ++ code ++ "!==" ++ result ++ "){throw new Test262Error('failed');}"
def inherited (result : String) :=
  "function Palette(){}Palette.prototype={red:0x1a,green:3,};" ++
  "var __palette=new Palette();" ++ test "delete __palette.red" "true" ++ test "__palette.red" result
def caughtCode (declaration : String) :=
  declaration ++ "try{x=3;delete x;x;throw new Test262Error('read');}" ++
    "catch(e){if(e instanceof ReferenceError!==true){throw new Test262Error('error');}}"
def effect (called : String) :=
  "var bIsFooCalled=false;var foo=function(){bIsFooCalled=true;};var d=delete foo();" ++
    "assert.sameValue(d,true,'result');assert.sameValue(bIsFooCalled," ++ called ++ ");"

theorem sloppy_missing : accepted (test "delete z" "true") Program.sloppy = true := by kernel_rfl
theorem implicit_binding : accepted ("x=4;" ++ test "delete x" "true") Program.sloppy =
    true := by kernel_rfl
theorem declared : accepted ("var y=4;" ++ test "delete this.y" "false") Program.sloppy =
    true := by kernel_rfl
theorem closed_function : accepted ("function MyFunction(){}" ++ test "delete MyFunction" "false")
    Program.sloppy = true := by kernel_rfl
theorem inherited_kept : accepted (inherited "26") Program.both = true := by kernel_rfl
theorem inherited_missing : accepted (inherited "undefined") Program.both = false := by kernel_rfl
theorem custom : accepted ("function MyFunction(){}var ref=new MyFunction();ref.prop=9;" ++
    "delete ref.prop;" ++ test "ref.prop" "undefined") Program.both = true := by kernel_rfl
theorem lexical_keys : accepted ("var BLUE_NUM=2;var BLUE_STR='2';var a={BLUE_NUM:8};" ++
    test "delete a[BLUE_NUM]" "true" ++ test "a[BLUE_STR]" "undefined") Program.both = true :=
  by kernel_rfl
theorem missing_reference : accepted (caughtCode "") Program.sloppy = true := by kernel_rfl
theorem early_throw : accepted (caughtCode "var x;") Program.sloppy = false := by kernel_rfl
theorem alias : accepted ("var obj=new Object();var ref=obj;delete ref;" ++ test "typeof obj" "'object'")
    Program.sloppy = true := by kernel_rfl
theorem intrinsic : accepted (test "delete Math.E" "false" ++
    "if(Math.E===undefined){throw new Test262Error('wrong');}") Program.sloppy = true :=
  by kernel_rfl
theorem with_call : accepted (effect "true") Program.both = true := by kernel_rfl
theorem skipped_call : accepted (effect "false") Program.both = false := by kernel_rfl
theorem non_reference : accepted ("var a={b:41};assert.sameValue(delete void a.b,true);" ++
    "assert.sameValue(delete +-~!3,true);assert.sameValue(delete {x:1},true);" ++
    "assert.sameValue(delete typeof -~!0,true);assert.sameValue(delete delete 4,true);")
    Program.both = true := by kernel_rfl
theorem text_absent : accepted (test "delete 'hello'[30]" "true") Program.both = true := by kernel_rfl
theorem text_present : accepted (test "delete 'hello'[1]" "false") Program.sloppy =
    true := by kernel_rfl
theorem nested : accepted ("var x;var y;assert((!delete x||delete y));assert(delete delete y);")
    Program.sloppy = true := by kernel_rfl
theorem dead_strict : accepted "assert((true||delete x));" (Program.check true) = false :=
  by kernel_rfl
theorem invalid_identifier : accepted "assert(delete undefined);" Program.both = false := by kernel_rfl
theorem early_error : accepted "if(true!==true){throw new Test262Error('msg'+delete x);}"
    (Program.check true) = false := by kernel_rfl
theorem separated : accepted "var result;result=delete\u000b\u000C\u00A0\u2028\u2029 6;assert.sameValue(result,true,'\\u000B');"
    Program.both = true := by kernel_rfl
end JsProof.Test262.DeleteScript
