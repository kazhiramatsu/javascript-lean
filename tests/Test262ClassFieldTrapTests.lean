import Test262ClassFieldTrap
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldTrap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassFieldTrap.parse
#print axioms JsProof.Test262.ClassFieldTrap.Program.accept
#print axioms JsProof.Test262.ClassFieldTrap.froze
#print axioms JsProof.Test262.ClassFieldTrap.closed_denies
#print axioms JsProof.Test262.ClassFieldTrap.stopped
#print axioms JsProof.Test262.ClassFieldTrap.empty_base
#print axioms JsProof.Test262.ClassFieldTrap.freeze_iff
#print axioms JsProof.Test262.ClassFieldTrap.fresh
#print axioms JsProof.Test262.ClassFieldTrap.reflect_iff
#print axioms JsProof.Test262.ClassFieldTrap.Reflected.updates
#print axioms JsProof.Test262.ClassFieldTrap.push_iff
#print axioms JsProof.Test262.ClassFieldTrap.log_iff
#print axioms JsProof.Test262.ClassFieldTrap.Route.live
#print axioms JsProof.Test262.ClassFieldTrap.Route.ordinary
#print axioms JsProof.Test262.ClassFieldTrap.route
#print axioms JsProof.Test262.ClassFieldTrap.unavailable
#print axioms JsProof.Test262.ClassFieldTrap.receiver_read
#print axioms JsProof.Test262.ClassFieldTrap.invoked
#print axioms JsProof.Test262.ClassFieldTrap.forwarded
#print axioms JsProof.Test262.ClassFieldTrap.delivered
#print axioms JsProof.Test262.ClassFieldTrap.thrown
#print axioms JsProof.Test262.ClassFieldTrap.context_iff
#print axioms JsProof.Test262.ClassFieldTrap.target_identity
#print axioms JsProof.Test262.ClassFieldTrap.start_iff
#print axioms JsProof.Test262.ClassFieldTrap.Started.forward
#print axioms JsProof.Test262.ClassFieldTrap.Started.finished
#print axioms JsProof.Test262.ClassFieldTrap.Started.abrupt
#print axioms JsProof.Test262.ClassFieldTrap.trap_iff
#print axioms JsProof.Test262.ClassFieldTrap.stays
#print axioms JsProof.Test262.ClassFieldTrap.read_iff
#print axioms JsProof.Test262.ClassFieldTrap.reads_iff
#print axioms JsProof.Test262.ClassFieldTrap.compared
#print axioms JsProof.Test262.ClassFieldTrap.log_checked
#print axioms JsProof.Test262.ClassFieldTrap.run_iff
#print axioms JsProof.Test262.ClassFieldTrap.accept_iff
#print axioms JsProof.Test262.ClassFieldTrap.passBoth

#print axioms JsProof.Objects.ClassDefinition.routed_ordinary
#print axioms JsProof.Objects.ClassDefinition.fillVia_ordinary
#print axioms JsProof.Objects.ClassDefinition.routed_true

#print axioms JsProof.Objects.ClassDefinition.routed_false

#print axioms JsProof.Objects.ClassDefinition.routed_throw
#print axioms JsProof.Objects.ClassDefinition.skip_after_type_error

#print axioms JsProof.Objects.ClassDefinition.skip_after_trap

#print axioms JsProof.Objects.ClassDefinition.filledVia_iff

def accepted (mode : Mode) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (Program.accept mode)
  | _ => false

def wrap (returnGap : String) :=
  "function ProxyBase(){return" ++ returnGap ++
  "new Proxy(this,{defineProperty:function(target,key,descriptor){"

def fail (before after arrow : String) :=
  wrap before ++ "throw" ++ after ++ "new Test262Error();}});}" ++
  "class Base extends ProxyBase{g=8;f=9;}assert.throws(Test262Error,()" ++
  arrow ++ "=>{new Base();});"

def frozenSource (first error : String) :=
  "class Test{g=" ++ first ++ ";f=2;}assert.throws(" ++ error ++
  ",function(){new Test();},'detail');"

def record (flag middle expected : String) :=
  "let arr=[];let expectedTarget=null;function ProxyBase(){expectedTarget=this;" ++
  "return new Proxy(this,{defineProperty:function(target,key,descriptor){" ++
  "arr.push(target);arr.push(key);arr.push(descriptor.value);" ++
  "assert.sameValue(descriptor.enumerable," ++ flag ++ ");" ++
  "assert.sameValue(descriptor.configurable,true);" ++
  "assert.sameValue(descriptor.writable,true);" ++
  "return Reflect.defineProperty(target,key,descriptor);}});}" ++
  "class Test extends ProxyBase{f=6;" ++ middle ++ "}" ++
  "let t=new Test();assert.sameValue(t.f,6);assert.sameValue(t.f,6);" ++
  "assert.compareArray(arr,[" ++ expected ++ "]);"

def originalTarget := "expectedTarget,'f',6"

theorem throws : accepted .trap (fail " " " " "") = true := by kernel_rfl
theorem missed_return : accepted .trap (fail "\n" " " "") = false := by kernel_rfl
theorem missed_throw : accepted .trap (fail " " "\n" "") = false := by kernel_rfl
theorem split_arrow : accepted .trap (fail " " " " "\n") = false := by kernel_rfl
theorem frozen : accepted .frozen (frozenSource "Object.freeze(this)" "TypeError") = true :=
  by kernel_rfl
theorem other_reason : accepted .frozen (frozenSource "Object.freeze(this)" "Test262Error") =
  false := by kernel_rfl
theorem unfrozen : accepted .frozen (frozenSource "4" "TypeError") = false := by kernel_rfl
theorem forwarded_log : accepted .log
  (record "true" "g='v';" (originalTarget ++ ",expectedTarget,'g','v'")) = true := by kernel_rfl
theorem no_compare : accepted .trap (record "true" "" originalTarget) = false := by kernel_rfl
theorem attr_mismatch : accepted .log (record "false" "" originalTarget) = false := by kernel_rfl
theorem key_order : accepted .log (record "true" "" "'f',6,expectedTarget") = false := by kernel_rfl
theorem wrong_identity : accepted .log (record "true" "" "6,'f',6") = false := by kernel_rfl
theorem not_executed : accepted .log (record "true" "" originalTarget ++ "new Test();") = false :=
  by kernel_rfl
end JsProof.Test262.ClassFieldTrap
