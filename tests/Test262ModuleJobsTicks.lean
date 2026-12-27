import Test262ModuleJobs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs.Ticks

private def probe := ModuleJobs.probe true

theorem suspendFirst : probe r#"var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');"# = some true := by kernel_rfl
theorem suspendFirstWrong : probe r#"var expected=['A','T']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');"# = some false := by kernel_rfl
theorem evaluateFirst : probe r#"var expected=['A','T']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');"# = some true := by kernel_rfl
theorem evaluateFirstWrong : probe r#"var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');"# = some false := by kernel_rfl
theorem awaitTwice : probe r#"var expected=['L','A','R','B']; var actual=[]; Promise.resolve(1).then(()=>actual.push('L')).then(()=>actual.push('R')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await null;actual.push('A');await true;actual.push('B');"# = some true := by kernel_rfl
theorem awaitTwiceWrong : probe r#"var expected=['L','R','A','B']; var actual=[]; Promise.resolve(1).then(()=>actual.push('L')).then(()=>actual.push('R')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await null;actual.push('A');await true;actual.push('B');"# = some false := by kernel_rfl
theorem mixedOrder : probe r#"var expected=['A','L','B','R','C']; var actual=[]; Promise.resolve(1).then(()=>actual.push('L')).then(()=>actual.push('R')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');actual.push('B');await 1;actual.push('C');"# = some true := by kernel_rfl
theorem mixedOrderWrong : probe r#"var expected=['A','L','B','C','R']; var actual=[]; Promise.resolve(1).then(()=>actual.push('L')).then(()=>actual.push('R')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');actual.push('B');await 1;actual.push('C');"# = some false := by kernel_rfl
theorem compareBeforeEnd : probe r#"var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await false;actual.push('A');await null;actual.push('B');"# = some true := by kernel_rfl
theorem compareBeforeEndWrong : probe r#"var expected=['T','A','B']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await false;actual.push('A');await null;actual.push('B');"# = some false := by kernel_rfl
theorem emptyChain : probe r#"var expected=[]; var actual=[]; Promise.resolve(1).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 2;actual.push('later');"# = some true := by kernel_rfl
theorem emptyChainWrong : probe r#"var expected=['later']; var actual=[]; Promise.resolve(1).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 2;actual.push('later');"# = some false := by kernel_rfl
theorem twoEarly : probe r#"var expected=['start','pause','end']; var actual=[]; Promise.resolve(undefined).then(()=>actual.push('end')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); actual.push('start');await actual.push('pause');"# = some true := by kernel_rfl
theorem twoEarlyWrong : probe r#"var expected=['pause','start','end']; var actual=[]; Promise.resolve(undefined).then(()=>actual.push('end')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); actual.push('start');await actual.push('pause');"# = some false := by kernel_rfl
theorem emptyLog : probe r#"var expected=[]; var actual=[]; Promise.resolve(1).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;"# = some true := by kernel_rfl
theorem emptyLogWrong : probe r#"var expected=['x']; var actual=[]; Promise.resolve(1).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;"# = some false := by kernel_rfl
theorem duplicatedTicks : probe r#"var expected=['x','x','x']; var actual=[]; Promise.resolve(NaN).then(()=>actual.push('x')).then(()=>actual.push('x')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('x');"# = some true := by kernel_rfl
theorem duplicatedTicksWrong : probe r#"var expected=['x','x']; var actual=[]; Promise.resolve(NaN).then(()=>actual.push('x')).then(()=>actual.push('x')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('x');"# = some false := by kernel_rfl
theorem pushedLength : probe r#"var expected=['A','x','B','y','C','z']; var actual=[]; Promise.resolve(1).then(()=>actual.push('x')).then(()=>actual.push('y')).then(()=>actual.push('z')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');await actual.push('B');await actual.push('C');"# = some true := by kernel_rfl
theorem pushedLengthWrong : probe r#"var expected=['x','A','y','B','z','C']; var actual=[]; Promise.resolve(1).then(()=>actual.push('x')).then(()=>actual.push('y')).then(()=>actual.push('z')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await actual.push('A');await actual.push('B');await actual.push('C');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleJobs.Ticks.suspendFirst
#print axioms JsProof.Test262.ModuleJobs.Ticks.suspendFirstWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.evaluateFirst
#print axioms JsProof.Test262.ModuleJobs.Ticks.evaluateFirstWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.awaitTwice
#print axioms JsProof.Test262.ModuleJobs.Ticks.awaitTwiceWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.mixedOrder
#print axioms JsProof.Test262.ModuleJobs.Ticks.mixedOrderWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.compareBeforeEnd
#print axioms JsProof.Test262.ModuleJobs.Ticks.compareBeforeEndWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.emptyChain
#print axioms JsProof.Test262.ModuleJobs.Ticks.emptyChainWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.twoEarly
#print axioms JsProof.Test262.ModuleJobs.Ticks.twoEarlyWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.emptyLog
#print axioms JsProof.Test262.ModuleJobs.Ticks.emptyLogWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.duplicatedTicks
#print axioms JsProof.Test262.ModuleJobs.Ticks.duplicatedTicksWrong
#print axioms JsProof.Test262.ModuleJobs.Ticks.pushedLength
#print axioms JsProof.Test262.ModuleJobs.Ticks.pushedLengthWrong

end JsProof.Test262.ModuleJobs.Ticks
