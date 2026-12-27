import Test262ClassOverride
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassOverride
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ClassOverride.parse
#print axioms JsProof.Test262.ClassOverride.Program.both
#print axioms JsProof.Test262.ClassOverride.Target.setup_parent
#print axioms JsProof.Test262.ClassOverride.overrides_iff
#print axioms JsProof.Test262.ClassOverride.counterfactual
#print axioms JsProof.Test262.ClassOverride.install_iff
#print axioms JsProof.Test262.ClassOverride.Installed.own
#print axioms JsProof.Test262.ClassOverride.setup_iff
#print axioms JsProof.Test262.ClassOverride.make_iff
#print axioms JsProof.Test262.ClassOverride.receiver_iff
#print axioms JsProof.Test262.ClassOverride.observe_iff
#print axioms JsProof.Test262.ClassOverride.trial_iff
#print axioms JsProof.Test262.ClassOverride.null_parent
#print axioms JsProof.Test262.ClassOverride.invoke_iff
#print axioms JsProof.Test262.ClassOverride.null_iff
#print axioms JsProof.Test262.ClassOverride.run_iff
#print axioms JsProof.Test262.ClassOverride.check_iff
#print axioms JsProof.Test262.ClassOverride.Passed.unique
#print axioms JsProof.Test262.ClassOverride.pass
#print axioms JsProof.Test262.ClassOverride.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

#print axioms JsProof.Objects.ClassDefinition.skipped
#print axioms JsProof.Objects.ClassDefinition.select_object
#print axioms JsProof.Objects.ClassDefinition.select_iff
#print axioms JsProof.Objects.ClassDefinition.through_get
#print axioms JsProof.Objects.ClassDefinition.getter_exception
#print axioms JsProof.Objects.ClassDefinition.constructor_effect
#print axioms JsProof.Objects.ClassDefinition.unsupported
#print axioms JsProof.Objects.ClassDefinition.install_iff
#print axioms JsProof.Objects.ClassDefinition.creates
#print axioms JsProof.Objects.ClassDefinition.Defined.effect
#print axioms JsProof.Objects.ClassDefinition.Defined.get
#print axioms JsProof.Objects.ClassDefinition.inherited_setter

#print axioms JsProof.Objects.ClassDefinition.inherited_definition

#print axioms JsProof.Test262.ClassBuild.define_iff
#print axioms JsProof.Test262.ClassBuild.seed_facts
#print axioms JsProof.Test262.ClassBuild.built
#print axioms JsProof.Test262.ClassBuild.extends_iff
#print axioms JsProof.Test262.ClassBuild.parent_get

def literal (name body tail : String) : String :=
  "function Base(){} Base.prototype={set " ++ name ++
  "(_){throw new Test262Error('poison');}};class C extends Base{" ++ body ++ "}" ++ tail

theorem ctor_works :
    accepted (literal "constructor" "" "new C();") = true := by kernel_rfl
theorem method_works : accepted (literal "m" "m(){return 19;}"
    "assert.sameValue(new C().m(),19);") = true := by kernel_rfl
theorem method_wrong : accepted (literal "m" "m(){return 19;}"
    "assert.sameValue(new C().m(),9);") = false := by kernel_rfl
theorem wrong_key : accepted (literal "other" "m(){return 19;}"
    "assert.sameValue(new C().m(),19);") = false := by kernel_rfl
theorem line_return : accepted (literal "m" "m(){return\n19;}"
    "assert.sameValue(new C().m(),19);") = false := by kernel_rfl

def staticCase (value : String) :=
  "function Base(){} Object.defineProperty(Base,'staticM',{set:function(){" ++
  "throw new Test262Error('x');}});class C extends Base{static staticM(){return 8;}}" ++
  "assert.sameValue(C.staticM()," ++ value ++ ",'method');"

theorem static_works : accepted (staticCase "8") = true := by kernel_rfl
theorem static_wrong : accepted (staticCase "9") = false := by kernel_rfl
theorem value_of : accepted ("class Obj extends Object{valueOf(){return 93;}}" ++
    "var obj=new Obj();assert.sameValue(obj.valueOf(),93);") = true := by kernel_rfl

def nullCase (flag saved value : String) :=
  "var invoked=false;var instance,savedArg;function A(arg){invoked=true;savedArg=arg;" ++
  "this.prop=7;} A.prototype=null;class C extends A{} instance=new C(11);" ++
  "assert.sameValue(invoked," ++ flag ++ ");assert.sameValue(savedArg," ++ saved ++
  ");assert.sameValue(instance.prop," ++ value ++ ");"

theorem invoked : accepted (nullCase "true" "11" "7") = true := by kernel_rfl
theorem stale_flag : accepted (nullCase "false" "11" "7") = false := by kernel_rfl
theorem stale_arg : accepted (nullCase "true" "12" "7") = false := by kernel_rfl
theorem stale_field : accepted (nullCase "true" "11" "9") = false := by kernel_rfl
end JsProof.Test262.ClassOverride
