import Test262SmTargetCall
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetCall.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(launch);" = some true := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = some true := by kernel_rfl
example : inspect true "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(launch);" = some false := by kernel_rfl
example : inspect false "var compiled=new Function('new.target;'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = some false := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(wrap);" = some false := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(undefined);" = some false := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j++)wrap(launch);for(let k=0;k<N;k++)new wrap(launch);" = some false := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=0;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(launch);" = none := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(null);const N=220;for(let j=0;j<N;j++)wrap(undefined);for(let k=0;k<N;k++)new wrap(launch);" = none := by kernel_rfl
example : inspect false "function launch(t){assert.sameValue(new.target,t)}let wrap=launch.bind(undefined);const N=220;for(let j=0;j<N;j\n++)wrap(undefined);for(let k=0;k<N;k++)new wrap(launch);" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;42'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = some false := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<9007199254740993;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(. . .[flight,null,7]);" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,t){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,eval){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target;'); function flight(t,b){assert.sameValue(new.target,t);}for (let k=0;k<2;k++) flight(undefined);for(let i=0;i<3;i++) new flight(...[flight,null,7]);;other()" = none := by kernel_rfl
example : inspect true "var compiled=new Function('new.target'); function fly(x,y){assert.sameValue(new.target,x);}" = none := by kernel_rfl
example : inspect false "" = none := by kernel_rfl

end JsProof.Test262.SmTargetCall.Tests

#print axioms JsProof.Test262.SmTargetCall.piece
#print axioms JsProof.Test262.SmTargetCall.scheme
#print axioms JsProof.Test262.SmTargetCall.lex
#print axioms JsProof.Test262.SmTargetCall.Mode
#print axioms JsProof.Test262.SmTargetCall.Mode.dynamic
#print axioms JsProof.Test262.SmTargetCall.Mode.arity
#print axioms JsProof.Test262.SmTargetCall.Arg
#print axioms JsProof.Test262.SmTargetCall.Row
#print axioms JsProof.Test262.SmTargetCall.Program
#print axioms JsProof.Test262.SmTargetCall.target
#print axioms JsProof.Test262.SmTargetCall.same
#print axioms JsProof.Test262.SmTargetCall.functionHead
#print axioms JsProof.Test262.SmTargetCall.counter
#print axioms JsProof.Test262.SmTargetCall.loopHead
#print axioms JsProof.Test262.SmTargetCall.argument
#print axioms JsProof.Test262.SmTargetCall.arguments
#print axioms JsProof.Test262.SmTargetCall.row
#print axioms JsProof.Test262.SmTargetCall.rows
#print axioms JsProof.Test262.SmTargetCall.parse
#print axioms JsProof.Test262.SmTargetCall.world
#print axioms JsProof.Test262.SmTargetCall.proto
#print axioms JsProof.Test262.SmTargetCall.function
#print axioms JsProof.Test262.SmTargetCall.bindId
#print axioms JsProof.Test262.SmTargetCall.wrapper
#print axioms JsProof.Test262.SmTargetCall.prototype
#print axioms JsProof.Test262.SmTargetCall.value
#print axioms JsProof.Test262.SmTargetCall.start
#print axioms JsProof.Test262.SmTargetCall.base
#print axioms JsProof.Test262.SmTargetCall.bindRealm
#print axioms JsProof.Test262.SmTargetCall.created
#print axioms JsProof.Test262.SmTargetCall.method
#print axioms JsProof.Test262.SmTargetCall.Active
#print axioms JsProof.Test262.SmTargetCall.active
#print axioms JsProof.Test262.SmTargetCall.Active.read
#print axioms JsProof.Test262.SmTargetCall.Active.kept
#print axioms JsProof.Test262.SmTargetCall.body
#print axioms JsProof.Test262.SmTargetCall.Dynamic
#print axioms JsProof.Test262.SmTargetCall.build
#print axioms JsProof.Test262.SmTargetCall.Built
#print axioms JsProof.Test262.SmTargetCall.build_iff
#print axioms JsProof.Test262.SmTargetCall.Built.active
#print axioms JsProof.Test262.SmTargetCall.Arg.val
#print axioms JsProof.Test262.SmTargetCall.Row.args
#print axioms JsProof.Test262.SmTargetCall.argumentRealm
#print axioms JsProof.Test262.SmTargetCall.vector
#print axioms JsProof.Test262.SmTargetCall.Expanded
#print axioms JsProof.Test262.SmTargetCall.vector_iff
#print axioms JsProof.Test262.SmTargetCall.supplied
#print axioms JsProof.Test262.SmTargetCall.supplied_iff
#print axioms JsProof.Test262.SmTargetCall.expected
#print axioms JsProof.Test262.SmTargetCall.checks
#print axioms JsProof.Test262.SmTargetCall.Compares
#print axioms JsProof.Test262.SmTargetCall.compares
#print axioms JsProof.Test262.SmTargetCall.Rounds
#print axioms JsProof.Test262.SmTargetCall.execute
#print axioms JsProof.Test262.SmTargetCall.Rounds.count
#print axioms JsProof.Test262.SmTargetCall.Rounds.last
#print axioms JsProof.Test262.SmTargetCall.Rounds.linear
#print axioms JsProof.Test262.SmTargetCall.binding
#print axioms JsProof.Test262.SmTargetCall.Routed
#print axioms JsProof.Test262.SmTargetCall.routed
#print axioms JsProof.Test262.SmTargetCall.cell
#print axioms JsProof.Test262.SmTargetCall.current
#print axioms JsProof.Test262.SmTargetCall.exact_target
#print axioms JsProof.Test262.SmTargetCall.step
#print axioms JsProof.Test262.SmTargetCall.result
#print axioms JsProof.Test262.SmTargetCall.Action
#print axioms JsProof.Test262.SmTargetCall.action
#print axioms JsProof.Test262.SmTargetCall.Action.allocated
#print axioms JsProof.Test262.SmTargetCall.Action.preserves
#print axioms JsProof.Test262.SmTargetCall.Row.accept
#print axioms JsProof.Test262.SmTargetCall.Visit
#print axioms JsProof.Test262.SmTargetCall.Trace
#print axioms JsProof.Test262.SmTargetCall.row_iff
#print axioms JsProof.Test262.SmTargetCall.Trace.count
#print axioms JsProof.Test262.SmTargetCall.Trace.finalObject
#print axioms JsProof.Test262.SmTargetCall.batch
#print axioms JsProof.Test262.SmTargetCall.Batch
#print axioms JsProof.Test262.SmTargetCall.batch_iff
#print axioms JsProof.Test262.SmTargetCall.approved
#print axioms JsProof.Test262.SmTargetCall.Runs
#print axioms JsProof.Test262.SmTargetCall.approved_iff
#print axioms JsProof.Test262.SmTargetCall.allocations
#print axioms JsProof.Test262.SmTargetCall.Batch.count
#print axioms JsProof.Test262.SmTargetCall.Batch.last
#print axioms JsProof.Test262.SmTargetCall.Pass
#print axioms JsProof.Test262.SmTargetCall.verified
#print axioms JsProof.Test262.SmTargetCall.Pass.replay
