import Test262SmTargetMethods
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetMethods.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (install plain ⟨"z","z",0,1⟩ 7 true).isSome = false := by kernel_rfl
example : ((install plain ⟨"f","z",0,1⟩ 7 true).bind
    (fun o => o.own (GeneratorMeta.key "z"))) = some (paired 7 true) := by kernel_rfl
example : ((install (ctor "K") ⟨"f","z",0,1⟩ 13 false).bind
    (fun o => o.own (GeneratorMeta.key "z"))) = some (paired 13 false) := by kernel_rfl
example : (install (ctor "K") ⟨"f","prototype",0,1⟩ 13 false).isSome = false := by kernel_rfl

example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = some true := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=3;" = some false := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(2);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = some false := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,o)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = none := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set a(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = none := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(v){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = none := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=2;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)K.y=7;" = none := by kernel_rfl
example : inspect "let o={xt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)},get x(){assert.sameValue(new.target,undefined)},set x(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}\nclass K{constructor(){assert.sameValue(new.target,K)}yt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}get y(){assert.sameValue(new.target,undefined)}set y(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}static zt(v){assert.sameValue(v,1);assert.sameValue(new.target,undefined)}static get z(){assert.sameValue(new.target,undefined)}static set z(v){assert.sameValue(v,7);assert.sameValue(new.target,undefined)}}const M=0;for(let a=0;a<M;a++)o.xt(1);for(let a=0;a<M;a++)o.x;for(let a=0;a<M;a++)o.x=7;for(let a=0;a<M;a++)K.zt(1);for(let a=0;a<M;a++)K.z;for(let a=0;a<M;a++)K.z=7;for(let a=0;a<M;a++)new K();let k=new K();for(let a=0;a<M;a++)k.yt(1);for(let a=0;a<M;a++)k.y;for(let a=0;a<M;a++)k.y=7;" = none := by kernel_rfl

end JsProof.Test262.SmTargetMethods.Tests

#print axioms JsProof.Test262.SmTargetMethods.lex
#print axioms JsProof.Test262.SmTargetMethods.Members
#print axioms JsProof.Test262.SmTargetMethods.Group
#print axioms JsProof.Test262.SmTargetMethods.Program
#print axioms JsProof.Test262.SmTargetMethods.check
#print axioms JsProof.Test262.SmTargetMethods.unary
#print axioms JsProof.Test262.SmTargetMethods.members
#print axioms JsProof.Test262.SmTargetMethods.repeatOn
#print axioms JsProof.Test262.SmTargetMethods.exercise
#print axioms JsProof.Test262.SmTargetMethods.parse
#print axioms JsProof.Test262.SmTargetMethods.method
#print axioms JsProof.Test262.SmTargetMethods.getFields
#print axioms JsProof.Test262.SmTargetMethods.setFields
#print axioms JsProof.Test262.SmTargetMethods.paired
#print axioms JsProof.Test262.SmTargetMethods.install
#print axioms JsProof.Test262.SmTargetMethods.Installed
#print axioms JsProof.Test262.SmTargetMethods.passed
#print axioms JsProof.Test262.SmTargetMethods.install_iff
#print axioms JsProof.Test262.SmTargetMethods.Installed.preserved
#print axioms JsProof.Test262.SmTargetMethods.Installed.link
#print axioms JsProof.Test262.SmTargetMethods.methods
#print axioms JsProof.Test262.SmTargetMethods.Functions
#print axioms JsProof.Test262.SmTargetMethods.Functions.kept
#print axioms JsProof.Test262.SmTargetMethods.plain
#print axioms JsProof.Test262.SmTargetMethods.proto
#print axioms JsProof.Test262.SmTargetMethods.ctor
#print axioms JsProof.Test262.SmTargetMethods.link
#print axioms JsProof.Test262.SmTargetMethods.assemble
#print axioms JsProof.Test262.SmTargetMethods.create
#print axioms JsProof.Test262.SmTargetMethods.Created
#print axioms JsProof.Test262.SmTargetMethods.create_iff
#print axioms JsProof.Test262.SmTargetMethods.Owner
#print axioms JsProof.Test262.SmTargetMethods.Owner.kept
#print axioms JsProof.Test262.SmTargetMethods.Active
#print axioms JsProof.Test262.SmTargetMethods.Created.ready
#print axioms JsProof.Test262.SmTargetMethods.Active.kept
#print axioms JsProof.Test262.SmTargetMethods.Active.read
#print axioms JsProof.Test262.SmTargetMethods.cell
#print axioms JsProof.Test262.SmTargetMethods.Route
#print axioms JsProof.Test262.SmTargetMethods.Owner.direct
#print axioms JsProof.Test262.SmTargetMethods.Owner.inherited
#print axioms JsProof.Test262.SmTargetMethods.Route.called
#print axioms JsProof.Test262.SmTargetMethods.Route.getter
#print axioms JsProof.Test262.SmTargetMethods.Route.setter
#print axioms JsProof.Test262.SmTargetMethods.frame
#print axioms JsProof.Test262.SmTargetMethods.respond
#print axioms JsProof.Test262.SmTargetMethods.Entered
#print axioms JsProof.Test262.SmTargetMethods.enter_iff
#print axioms JsProof.Test262.SmTargetMethods.response
#print axioms JsProof.Test262.SmTargetMethods.MethodCall
#print axioms JsProof.Test262.SmTargetMethods.GetterCall
#print axioms JsProof.Test262.SmTargetMethods.SetterCall
#print axioms JsProof.Test262.SmTargetMethods.getter
#print axioms JsProof.Test262.SmTargetMethods.setter
#print axioms JsProof.Test262.SmTargetMethods.Repeat
#print axioms JsProof.Test262.SmTargetMethods.repeat_iff
#print axioms JsProof.Test262.SmTargetMethods.Group.ok
#print axioms JsProof.Test262.SmTargetMethods.Cycles
#print axioms JsProof.Test262.SmTargetMethods.cycles_iff
#print axioms JsProof.Test262.SmTargetMethods.Construct
#print axioms JsProof.Test262.SmTargetMethods.Construct.receiver
#print axioms JsProof.Test262.SmTargetMethods.construct
#print axioms JsProof.Test262.SmTargetMethods.Allocation
#print axioms JsProof.Test262.SmTargetMethods.allocate
#print axioms JsProof.Test262.SmTargetMethods.Allocation.count
#print axioms JsProof.Test262.SmTargetMethods.approved
#print axioms JsProof.Test262.SmTargetMethods.Observed
#print axioms JsProof.Test262.SmTargetMethods.Runs
#print axioms JsProof.Test262.SmTargetMethods.approved_iff
#print axioms JsProof.Test262.SmTargetMethods.assignment
#print axioms JsProof.Test262.SmTargetMethods.Runs.last
#print axioms JsProof.Test262.SmTargetMethods.Pass
#print axioms JsProof.Test262.SmTargetMethods.verified
#print axioms JsProof.Test262.SmTargetMethods.Pass.replay
