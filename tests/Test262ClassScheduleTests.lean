import Test262ClassSchedule
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSchedule
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassSchedule.field_over_accessor
#print axioms JsProof.Test262.ClassSchedule.parse
#print axioms JsProof.Test262.ClassSchedule.Program.both
#print axioms JsProof.Test262.ClassSchedule.Program.helpers
#print axioms JsProof.Test262.ClassSchedule.post_iff
#print axioms JsProof.Test262.ClassSchedule.step_iff
#print axioms JsProof.Test262.ClassSchedule.raise_iff
#print axioms JsProof.Test262.ClassSchedule.capture_iff
#print axioms JsProof.Test262.ClassSchedule.applied_iff
#print axioms JsProof.Test262.ClassSchedule.declared_iff
#print axioms JsProof.Test262.ClassSchedule.allocation_iff
#print axioms JsProof.Test262.ClassSchedule.constructed_iff
#print axioms JsProof.Test262.ClassSchedule.probe_iff
#print axioms JsProof.Test262.ClassSchedule.Probed.after
#print axioms JsProof.Test262.ClassSchedule.check_eq
#print axioms JsProof.Test262.ClassSchedule.step_iff_action
#print axioms JsProof.Test262.ClassSchedule.execute_iff
#print axioms JsProof.Test262.ClassSchedule.Declared.recorded
#print axioms JsProof.Test262.ClassSchedule.Constructed.used
#print axioms JsProof.Test262.ClassSchedule.Step.preserves
#print axioms JsProof.Test262.ClassSchedule.Executes.preserves
#print axioms JsProof.Test262.ClassSchedule.repeated
#print axioms JsProof.Test262.ClassSchedule.raised_iff
#print axioms JsProof.Test262.ClassSchedule.Raised.keys
#print axioms JsProof.Test262.ClassSchedule.Raised.before_throw
#print axioms JsProof.Test262.ClassSchedule.first_failed
#print axioms JsProof.Test262.ClassSchedule.name_error_iff
#print axioms JsProof.Test262.ClassSchedule.run_iff
#print axioms JsProof.Test262.ClassSchedule.check_iff
#print axioms JsProof.Test262.ClassSchedule.Passed.unique
#print axioms JsProof.Test262.ClassSchedule.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

#print axioms JsProof.Objects.ClassDefinition.capture_iff
#print axioms JsProof.Objects.ClassDefinition.captured_iff
#print axioms JsProof.Objects.ClassDefinition.Captured.initializers
#print axioms JsProof.Objects.ClassDefinition.key_exception
#print axioms JsProof.Objects.ClassDefinition.initializer_exception
#print axioms JsProof.Objects.ClassDefinition.write_normal
#print axioms JsProof.Objects.ClassDefinition.no_user_throw
#print axioms JsProof.Objects.ClassDefinition.fill_cons
#print axioms JsProof.Objects.ClassDefinition.filled_iff
#print axioms JsProof.Objects.ClassDefinition.interrupted_iff
#print axioms JsProof.Objects.ClassDefinition.Interrupted.prefix
#print axioms JsProof.Objects.ClassDefinition.skip_tail

def withHelper (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any Program.helpers
  | _ => false

def verify (id key value : String) :=
  "verifyProperty(" ++ id ++ ",'" ++ key ++ "',{value:" ++ value ++
  ",enumerable:true,configurable:true,writable:true,});"

def late (actual : String) :=
  "var x=false;var C=class{[x]=x;}\nvar c1=new C();x=true;var c2=new C();" ++
    verify "c1" "false" "false" ++ verify "c2" "false" actual ++
    "assert.sameValue(c2.hasOwnProperty('true'),false);"

theorem read_late : withHelper (late "true") = true := by kernel_rfl
theorem stale_value : withHelper (late "false") = false := by kernel_rfl
theorem missing_helper : accepted (late "true") = false := by kernel_rfl

def interleaved (a b stat : String) :=
  "let i=4;class C{[i++]=i++;static[i++]=i++;[i++]=i++;}let c=new C();" ++
  verify "c" "4" a ++ verify "c" "6" b ++ verify "C" "5" stat ++
  "assert.sameValue(i,10);assert.sameValue(C.hasOwnProperty('4'),false);"

theorem phase_order : withHelper (interleaved "8" "9" "7") = true := by kernel_rfl
theorem early_value : withHelper (interleaved "7" "9" "8") = false := by kernel_rfl

def twice (finalValue : String) :=
  "var x=3;class C{[x++]=x++;[x++]=x++;}var c1=new C();var c2=new C();" ++
  verify "c1" "3" "5" ++ verify "c1" "4" "6" ++ verify "c2" "3" "7" ++
  verify "c2" "4" finalValue

theorem reuse : withHelper (twice "8") = true := by kernel_rfl
theorem recomputed : withHelper (twice "10") = false := by kernel_rfl

def inherited := "class Super{set f(v){throw new Test262Error();}}" ++
  "class Base extends Super{f='own';}let o=new Base();" ++ verify "o" "f" "'own'"

theorem defines_over_setter : withHelper inherited = true := by kernel_rfl
theorem cannot_repeat : withHelper (inherited ++ verify "o" "f" "'own'") = false := by kernel_rfl
theorem is_gone : withHelper (inherited ++ "assert.sameValue(o.hasOwnProperty('f'),false);") =
    true := by kernel_rfl

theorem dynamic_constructor : accepted
    ("var x='constructor';class C1{[x];}var c1=new C1();" ++
    "assert.sameValue(c1.hasOwnProperty('constructor'),true);" ++
    "assert.sameValue(C1.hasOwnProperty('constructor'),false);") = true := by kernel_rfl
theorem static_constructor : withHelper
    ("class C1{static['constructor'];}" ++ verify "C1" "constructor" "undefined" ++
    "class C2{static['constructor']=9;}" ++ verify "C2" "constructor" "9") = true := by kernel_rfl
theorem not_private : withHelper
    ("class C1{['#constructor'];}var c1=new C1();" ++
    "assert.sameValue(Object.prototype.hasOwnProperty.call(C1,'#constructor'),false);" ++
    verify "c1" "#constructor" "undefined") = true := by kernel_rfl

def abrupt (want : String) :=
  "var x=5;function fn1(){x+=3;}function fn2(){throw new Test262Error();}" ++
  "var C=class{x=fn1();y=fn2();z=fn1();}\nassert.throws(Test262Error,function(){new C();});" ++
  "assert.sameValue(x," ++ want ++ ");"

theorem prior_effect : accepted (abrupt "8") = true := by kernel_rfl
theorem later_effect : accepted (abrupt "11") = false := by kernel_rfl

def keyError (stat want : String) :=
  "assert.throws(Test262Error,function(){class C{" ++ stat ++
  "[abruptCompletion()];[neverExecuted=false];}},'not reached');" ++
  "assert.sameValue(neverExecuted," ++ want ++ ");"
def names (want : String) :=
  "function abruptCompletion(){throw new Test262Error();}let neverExecuted=true;" ++
  keyError "" "true" ++ keyError "static" want

theorem skipped_name : accepted (names "true") = true := by kernel_rfl
theorem executed_name : accepted (names "false") = false := by kernel_rfl
theorem bad_postfix : withHelper ("var x=1;class C{[x\n++]=4;}var c=new C();" ++
    verify "c" "1" "4") = false := by kernel_rfl
theorem unsupported_asi : withHelper ("var C=class{['x']=4;}var c=new C();" ++
    verify "c" "x" "4") = false := by kernel_rfl
end JsProof.Test262.ClassSchedule
