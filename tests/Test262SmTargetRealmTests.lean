import Test262SmTargetRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetRealm.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : unbox ⟨.other,7⟩ = some 7 := by kernel_rfl
example : unbox ⟨.home,7⟩ = none := by kernel_rfl
example : compare (CallTarget.enter 7 7 [.object 8] (some 10)) = some false := by kernel_rfl
example : safe (GeneratorMeta.key "constructor") = false := by kernel_rfl

example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = some true := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(undefined).mark,false);" = some true := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).other,true);" = some false := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(undefined).mark,true);" = some false := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === q;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = some false := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target == arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = some false := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=other.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<0;j++)assert.sameValue(new F(F).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j\n++)assert.sameValue(new F(F).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm(1).global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(host).mark,true);" = none := by kernel_rfl
example : inspect "var host=$262.createRealm().global;let F=host.eval('(function (arg){this.mark = new.target === arg;})');for(let j=0;j<2;j++)assert.sameValue(new F(F).mark,true);host.eval('0');" = none := by kernel_rfl

end JsProof.Test262.SmTargetRealm.Tests

#print axioms JsProof.Test262.SmTargetRealm.lex
#print axioms JsProof.Test262.SmTargetRealm.Program
#print axioms JsProof.Test262.SmTargetRealm.parse
#print axioms JsProof.Test262.SmTargetRealm.body
#print axioms JsProof.Test262.SmTargetRealm.decode
#print axioms JsProof.Test262.SmTargetRealm.Parsed
#print axioms JsProof.Test262.SmTargetRealm.decode_iff
#print axioms JsProof.Test262.SmTargetRealm.Ref
#print axioms JsProof.Test262.SmTargetRealm.unbox
#print axioms JsProof.Test262.SmTargetRealm.unbox_iff
#print axioms JsProof.Test262.SmTargetRealm.distinct
#print axioms JsProof.Test262.SmTargetRealm.realm
#print axioms JsProof.Test262.SmTargetRealm.imported
#print axioms JsProof.Test262.SmTargetRealm.created
#print axioms JsProof.Test262.SmTargetRealm.Active
#print axioms JsProof.Test262.SmTargetRealm.active
#print axioms JsProof.Test262.SmTargetRealm.Active.read
#print axioms JsProof.Test262.SmTargetRealm.engine
#print axioms JsProof.Test262.SmTargetRealm.ForeignCall
#print axioms JsProof.Test262.SmTargetRealm.foreign_iff
#print axioms JsProof.Test262.SmTargetRealm.disabled
#print axioms JsProof.Test262.SmTargetRealm.cell
#print axioms JsProof.Test262.SmTargetRealm.instantiate
#print axioms JsProof.Test262.SmTargetRealm.write
#print axioms JsProof.Test262.SmTargetRealm.Safe
#print axioms JsProof.Test262.SmTargetRealm.preserve
#print axioms JsProof.Test262.SmTargetRealm.Active.kept
#print axioms JsProof.Test262.SmTargetRealm.count
#print axioms JsProof.Test262.SmTargetRealm.installed
#print axioms JsProof.Test262.SmTargetRealm.set
#print axioms JsProof.Test262.SmTargetRealm.read
#print axioms JsProof.Test262.SmTargetRealm.assign
#print axioms JsProof.Test262.SmTargetRealm.construct
#print axioms JsProof.Test262.SmTargetRealm.argument
#print axioms JsProof.Test262.SmTargetRealm.call
#print axioms JsProof.Test262.SmTargetRealm.compare
#print axioms JsProof.Test262.SmTargetRealm.observed
#print axioms JsProof.Test262.SmTargetRealm.local_rejected
#print axioms JsProof.Test262.SmTargetRealm.unrelated
#print axioms JsProof.Test262.SmTargetRealm.Visit
#print axioms JsProof.Test262.SmTargetRealm.Visit.agrees
#print axioms JsProof.Test262.SmTargetRealm.repeated
#print axioms JsProof.Test262.SmTargetRealm.visits_count
#print axioms JsProof.Test262.SmTargetRealm.safe
#print axioms JsProof.Test262.SmTargetRealm.safe_iff
#print axioms JsProof.Test262.SmTargetRealm.approved
#print axioms JsProof.Test262.SmTargetRealm.Runs
#print axioms JsProof.Test262.SmTargetRealm.approved_iff
#print axioms JsProof.Test262.SmTargetRealm.Runs.last
#print axioms JsProof.Test262.SmTargetRealm.Pass
#print axioms JsProof.Test262.SmTargetRealm.verified
#print axioms JsProof.Test262.SmTargetRealm.Pass.replay
