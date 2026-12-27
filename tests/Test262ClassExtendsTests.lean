import Test262ClassExtends
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassExtends.parse
#print axioms JsProof.Test262.ClassExtends.Program.both
#print axioms JsProof.Test262.ClassExtends.catches_iff
#print axioms JsProof.Test262.ClassExtends.expect_iff
#print axioms JsProof.Test262.ClassExtends.rejection_iff
#print axioms JsProof.Test262.ClassExtends.Attempt.skipped
#print axioms JsProof.Test262.ClassExtends.Attempt.read
#print axioms JsProof.Test262.ClassExtends.attempts_iff
#print axioms JsProof.Test262.ClassExtends.counted_once
#print axioms JsProof.Test262.ClassExtends.count_iff
#print axioms JsProof.Test262.ClassExtends.getter_iff
#print axioms JsProof.Test262.ClassExtends.boundClass_iff
#print axioms JsProof.Test262.ClassExtends.newTarget
#print axioms JsProof.Test262.ClassExtends.comma_iff
#print axioms JsProof.Test262.ClassExtends.sequence_iff
#print axioms JsProof.Test262.ClassExtends.no_get_math
#print axioms JsProof.Test262.ClassExtends.invalid_iff
#print axioms JsProof.Test262.ClassExtends.run_iff
#print axioms JsProof.Test262.ClassExtends.check_iff
#print axioms JsProof.Test262.ClassExtends.Passed.unique
#print axioms JsProof.Test262.ClassExtends.pass
#print axioms JsProof.Test262.ClassExtends.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

#print axioms JsProof.Objects.ClassDefinition.constructor_iff
#print axioms JsProof.Objects.ClassDefinition.bound_iff
#print axioms JsProof.Objects.ClassDefinition.proxy_iff
#print axioms JsProof.Objects.ClassDefinition.not_constructor
#print axioms JsProof.Objects.ClassDefinition.gate_exact
#print axioms JsProof.Objects.ClassDefinition.no_get
#print axioms JsProof.Objects.ClassDefinition.nonconstructor_family

def reject (cls parent : String) (err := "TypeError") :=
  "assert.throws(" ++ err ++ ",function(){class " ++ cls ++ " extends " ++ parent ++ "{}});"

def poisonText := "get:function(){throw new Test262Error('unexpected');},"
def throwing (name : String) :=
  "Object.defineProperty(" ++ name ++ ",'prototype',{" ++ poisonText ++ "});"

def chain (named anon err : String) (direct : Bool) :=
  named ++ (if direct then throwing "fn" else "") ++ reject "A" "fn" ++
  "var bound=(" ++ anon ++ ").bind();" ++ throwing "bound" ++ reject "C" "bound" ++
  "var proxy=new Proxy(" ++ anon ++ ",{" ++ (if direct then poisonText else "") ++ "});" ++
  reject "C" "proxy" err

theorem triple_arrow : accepted
    (chain "var fn=()=>{};" "()=>{}" "TypeError" true) = true := by kernel_rfl
theorem triple_async : accepted
    (chain "async function fn(){}" "async function(){}" "TypeError" true) = true := by kernel_rfl
theorem triple_generator : accepted
    (chain "function* fn(){}" "function*(){}" "TypeError" false) = true := by kernel_rfl
theorem triple_async_generator : accepted
    (chain "async function* fn(){}" "async function*(){}" "TypeError" false) = true := by kernel_rfl
theorem wrong_trap : accepted
    (chain "var fn=()=>{};" "()=>{}" "Test262Error" true) = false := by kernel_rfl
theorem async_break : accepted
    (chain "async\nfunction fn(){}" "async function(){}" "TypeError" true) = false := by kernel_rfl

def expr (target : String) :=
  "assert.throws(TypeError,()=>{var C=class extends (" ++ target ++ "){};});"
theorem unconstructible : accepted (expr "()=>{}") = true := by kernel_rfl
theorem async_parent : accepted (expr "async ()=>{}") = true := by kernel_rfl
theorem invalid_arrow : accepted (expr "async ()\n=>{}") = false := by kernel_rfl
theorem missing_prototype : accepted (reject "P" "Proxy") = true := by kernel_rfl

def plainBase := "var Base=function(){}.bind();"
theorem missing_bound : accepted (plainBase ++ reject "C" "Base") = true := by kernel_rfl
theorem setter_only : accepted (plainBase ++
    "Object.defineProperty(Base,'prototype',{set:function(){throw new Test262Error('x');}});" ++
    reject "C" "Base") = true := by kernel_rfl

def counted (v : String) :=
  "Object.defineProperty(Base,'prototype',{get:function(){calls++;return " ++ v ++
  ";},configurable:true});"

def countedCase (n m value : String) :=
  "var calls=3;" ++ plainBase ++ counted "null" ++ "class C extends Base{}" ++
  "assert.sameValue(calls," ++ n ++ ");calls=7;" ++ counted value ++
  reject "C" "Base" ++ "assert.sameValue(calls," ++ m ++ ");"

theorem two_getters : accepted (countedCase "4" "8" "19") = true := by kernel_rfl
theorem first_skipped : accepted (countedCase "3" "8" "19") = false := by kernel_rfl
theorem second_skipped : accepted (countedCase "4" "7" "19") = false := by kernel_rfl
theorem no_error : accepted (countedCase "4" "8" "null") = false := by kernel_rfl
theorem bound_prototype : accepted ("var bound=function(){}.bind();bound.prototype={};" ++
    "class C extends bound{}assert.sameValue(Object.getPrototypeOf(new C()),C.prototype);") =
      true := by kernel_rfl

def invalidBody (x : String) := reject "C" x ++ reject "C" "Math.abs" ++
  "assert.throws(TypeError,function(){Math.abs.prototype=14;class C extends Math.abs{}});" ++
  "delete Math.abs.prototype;"

theorem wrong_heritage : accepted (invalidBody "12") = true := by kernel_rfl
theorem invalid_parse : accepted (invalidBody "-1") = false := by kernel_rfl

def sequenced (n : String) :=
  "var calls=8;class C{}class D extends(calls++,C){}assert.sameValue(calls," ++ n ++
  ");assert.sameValue(typeof D,'function');assert.sameValue(Object.getPrototypeOf(D),C);" ++
  "assert.sameValue(C.prototype,Object.getPrototypeOf(D.prototype));"
theorem effect : accepted (sequenced "9") = true := by kernel_rfl
theorem skipped : accepted (sequenced "8") = false := by kernel_rfl
end JsProof.Test262.ClassExtends
