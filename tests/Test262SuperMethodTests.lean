import Test262SuperMethod
import Test262Reflexivity

/-!
Independent controls for the scope chain, explicit receiver, errors
in the inner source and shadowing of prototype data.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperMethod
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2500000
#print axioms JsProof.Test262.SuperMethod.parse
#print axioms JsProof.Test262.SuperMethod.Program.both
#print axioms JsProof.Test262.SuperMethod.seek_iff
#print axioms JsProof.Test262.SuperMethod.inherited
#print axioms JsProof.Test262.SuperMethod.eval_source
#print axioms JsProof.Test262.SuperMethod.direct_equivalence
#print axioms JsProof.Test262.SuperMethod.entered
#print axioms JsProof.Test262.SuperMethod.call_iff
#print axioms JsProof.Test262.SuperMethod.get_iff
#print axioms JsProof.Test262.SuperMethod.query_iff
#print axioms JsProof.Test262.SuperMethod.Chain.entered
#print axioms JsProof.Test262.SuperMethod.Chain.check_iff
#print axioms JsProof.Test262.SuperMethod.probe_iff
#print axioms JsProof.Test262.SuperMethod.accessor_iff
#print axioms JsProof.Test262.SuperMethod.site_iff
#print axioms JsProof.Test262.SuperMethod.method_identity
#print axioms JsProof.Test262.SuperMethod.getter_identity
#print axioms JsProof.Test262.SuperMethod.both_paths
#print axioms JsProof.Test262.SuperMethod.own_receiver
#print axioms JsProof.Test262.SuperMethod.run_iff
#print axioms JsProof.Test262.SuperMethod.check_iff
#print axioms JsProof.Test262.SuperMethod.Passed.unique
#print axioms JsProof.Test262.SuperMethod.pass
#print axioms JsProof.Test262.SuperMethod.passBoth

def accepted (code : String) : Bool :=
  match lexAll code with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def reads (a b : String) := "method(){fromA=" ++ a ++ ";fromB=" ++ b ++ ";}"
def checks (a b : String) := "assert.sameValue(fromA,'" ++ a ++ "');assert.sameValue(fromB,'" ++ b ++ "');"
def cls (a b : String) :=
  "var fromA,fromB;class A{}class B extends A{}class C extends B{" ++ reads a b ++
    "}A.prototype.fromA='top';A.prototype.fromB='hidden';B.prototype.fromB='middle';" ++
    "C.prototype.fromA='home';C.prototype.fromB='own';C.prototype.method();"
def obj (a b : String) :=
  "var fromA,fromB;var A={fromA:'top',fromB:'hidden'};var B={fromB:'middle'};" ++
    "Object.setPrototypeOf(B,A);var obj={fromA:'home',fromB:'own'," ++ reads a b ++
    "};Object.setPrototypeOf(obj,B);obj.method();"

def classSelf (a b : String) :=
  "var viaCall;var viaMember;class Parent{getThis(){return this;}get This(){return this;}}" ++
    "class C extends Parent{method(){viaCall=" ++ a ++ "();viaMember=" ++ b ++
    ";}}C.prototype.method();assert.sameValue(viaCall,C.prototype,'call');" ++
    "assert.sameValue(viaMember,C.prototype,'get');"

def objectSelf :=
  "var viaCall;var viaMember;var parent={getThis:function(){return this;},get This(){return this;}};" ++
  "var obj={method(){viaCall=super.getThis();viaMember=super['This'];}};" ++
  "Object.setPrototypeOf(obj,parent);obj.method();assert.sameValue(viaCall,obj);assert.sameValue(viaMember,obj);"

theorem shadows : accepted (cls "super.fromA" "super['fromB']" ++ checks "top" "middle") =
    true := by kernel_rfl
theorem own_ignored : accepted (obj "super.fromA" "super.fromB" ++ checks "home" "own") =
    false := by kernel_rfl
theorem closer_wins : accepted (cls "super.fromA" "super.fromB" ++ checks "top" "hidden") =
    false := by kernel_rfl
theorem arrow_eval : accepted (obj "(()=>{return super.fromA;})()" "eval('super[\"fromB\"];')" ++
    checks "top" "middle") = true := by kernel_rfl
theorem swapped : accepted (cls "eval('super.fromB;')" "(()=>{return super['fromA'];})()" ++
    checks "middle" "top") = true := by kernel_rfl
theorem inner_suffix : accepted (cls "eval('super.fromA;false;')" "super.fromB" ++
    checks "top" "middle") = false := by kernel_rfl
theorem restricted : accepted (cls "(()=>{return/*\n*/super.fromA;})()" "super.fromB" ++
    checks "top" "middle") = false := by kernel_rfl
theorem getter_call : accepted (classSelf "super['getThis']" "super.This") = true := by kernel_rfl
theorem not_a_method : accepted (classSelf "super.This" "super.getThis") = false := by kernel_rfl
theorem object_receiver : accepted objectSelf = true := by kernel_rfl
theorem instance_receiver : Program.both .instance = true := by kernel_rfl
end JsProof.Test262.SuperMethod
