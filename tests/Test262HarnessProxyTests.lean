import Test262HarnessProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessProxy.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var traps=allowProxyTraps();function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('deleteProperty');assertTrapThrows('get');" = some true := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapSucceeds('set');assertTrapThrows('ownKeys');" = some true := by kernel_rfl
example : inspect "var traps=allowProxyTraps();function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw\nnew Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('deleteProperty');assertTrapThrows('get');" = none := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapSucceeds('enumerate');assertTrapSucceeds('set');assertTrapThrows('ownKeys');" = some false := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapThrows('set');assertTrapThrows('ownKeys');" = some false := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapSucceeds('set');assertTrapSucceeds('ownKeys');" = some false := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==traps[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapSucceeds('set');assertTrapThrows('ownKeys');" = none := by kernel_rfl
example : inspect "var traps=allowProxyTraps();function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=false;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('deleteProperty');assertTrapThrows('get');" = none := by kernel_rfl
example : inspect "var traps=allowProxyTraps();function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('ignored');assertTrapThrows('get');" = none := by kernel_rfl
example : inspect "var overrides={enumerate:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapSucceeds('set');assertTrapThrows('ownKeys');" = none := by kernel_rfl
example : inspect "var overrides={set:function(){},enumerate:function(){},};var traps=allowProxyTraps(overrides);function assertTrapSucceeds(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}if(traps[trap]!==overrides[trap]){throw new Test262Error('test '+trap+' invalid');}var threw=false;try{traps[trap]();}catch(e){threw=true;}if(threw){throw new Test262Error('test '+trap+' invalid');}}function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}assertTrapThrows('enumerate');assertTrapSucceeds('set');assertTrapThrows('ownKeys');test();" = none := by kernel_rfl
example : inspect "var traps=allowProxyTraps();function assertTrapThrows(trap){if(typeof traps[trap]!=='function'){throw new Test262Error('test '+trap+' invalid');}var failedToThrow=false;try{traps[trap]();failedToThrow=true;}catch(e){}if(failedToThrow){throw new Test262Error('test '+trap+' invalid');}}" = some false := by kernel_rfl

end JsProof.Test262.HarnessProxy.Tests

#print axioms JsProof.Test262.HarnessProxy.lex
#print axioms JsProof.Test262.HarnessProxy.catalog
#print axioms JsProof.Test262.HarnessProxy.Probe
#print axioms JsProof.Test262.HarnessProxy.Program
#print axioms JsProof.Test262.HarnessProxy.Closure
#print axioms JsProof.Test262.HarnessProxy.Slot
#print axioms JsProof.Test262.HarnessProxy.Table
#print axioms JsProof.Test262.HarnessProxy.lookup
#print axioms JsProof.Test262.HarnessProxy.makeObject
#print axioms JsProof.Test262.HarnessProxy.literals
#print axioms JsProof.Test262.HarnessProxy.select
#print axioms JsProof.Test262.HarnessProxy.removed
#print axioms JsProof.Test262.HarnessProxy.override
#print axioms JsProof.Test262.HarnessProxy.defaulted
#print axioms JsProof.Test262.HarnessProxy.collect
#print axioms JsProof.Test262.HarnessProxy.Installed
#print axioms JsProof.Test262.HarnessProxy.installed
#print axioms JsProof.Test262.HarnessProxy.Setup
#print axioms JsProof.Test262.HarnessProxy.prepare
#print axioms JsProof.Test262.HarnessProxy.resolveCall
#print axioms JsProof.Test262.HarnessProxy.identified
#print axioms JsProof.Test262.HarnessProxy.Local
#print axioms JsProof.Test262.HarnessProxy.Act
#print axioms JsProof.Test262.HarnessProxy.invoke
#print axioms JsProof.Test262.HarnessProxy.caught
#print axioms JsProof.Test262.HarnessProxy.attempt
#print axioms JsProof.Test262.HarnessProxy.normal
#print axioms JsProof.Test262.HarnessProxy.abrupt
#print axioms JsProof.Test262.HarnessProxy.probe
#print axioms JsProof.Test262.HarnessProxy.Probed
#print axioms JsProof.Test262.HarnessProxy.probed
#print axioms JsProof.Test262.HarnessProxy.loop
#print axioms JsProof.Test262.HarnessProxy.Trace
#print axioms JsProof.Test262.HarnessProxy.trace
#print axioms JsProof.Test262.HarnessProxy.run
#print axioms JsProof.Test262.HarnessProxy.Execution
#print axioms JsProof.Test262.HarnessProxy.executed
#print axioms JsProof.Test262.HarnessProxy.Runs
#print axioms JsProof.Test262.HarnessProxy.approved
#print axioms JsProof.Test262.HarnessProxy.complete
#print axioms JsProof.Test262.HarnessProxy.approved_iff
#print axioms JsProof.Test262.HarnessProxy.Decode.trap
#print axioms JsProof.Test262.HarnessProxy.Decode.fields
#print axioms JsProof.Test262.HarnessProxy.Decode.errorBranch
#print axioms JsProof.Test262.HarnessProxy.Decode.signature
#print axioms JsProof.Test262.HarnessProxy.Decode.beginProbe
#print axioms JsProof.Test262.HarnessProxy.Decode.endProbe
#print axioms JsProof.Test262.HarnessProxy.Decode.catchPart
#print axioms JsProof.Test262.HarnessProxy.Decode.throwsDef
#print axioms JsProof.Test262.HarnessProxy.Decode.succeedsDef
#print axioms JsProof.Test262.HarnessProxy.Decode.checks
#print axioms JsProof.Test262.HarnessProxy.parse
#print axioms JsProof.Test262.HarnessProxy.Pass
#print axioms JsProof.Test262.HarnessProxy.verified
#print axioms JsProof.Test262.HarnessProxy.Pass.replay
