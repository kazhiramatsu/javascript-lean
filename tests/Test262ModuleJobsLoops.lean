import Test262ModuleJobs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs.Loops

private def probe := ModuleJobs.probe false

theorem oneStep : probe r#"var values=[]; var p=Promise.resolve().then(()=>{values.push(1);return false;}); while(await p){} assert.sameValue(values[0],1); $DONE();"# = some true := by kernel_rfl
theorem oneStepWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{values.push(1);return false;}); while(await p){} assert.sameValue(values[0],99); $DONE();"# = some false := by kernel_rfl
theorem singleLength : probe r#"var values=[]; var p=Promise.resolve().then(()=>{values.push(1);return false;}); while(await p){} assert.sameValue(values.length,1); $DONE();"# = some true := by kernel_rfl
theorem singleLengthWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{values.push(1);return false;}); while(await p){} assert.sameValue(values.length,0); $DONE();"# = some false := by kernel_rfl
theorem pendingExit : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return false;});values.push(1);return false;}); while(await p){} assert.sameValue(values.length,2); $DONE();"# = some true := by kernel_rfl
theorem pendingExitWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return false;});values.push(1);return false;}); while(await p){} assert.sameValue(values.length,3); $DONE();"# = some false := by kernel_rfl
theorem callbackBeforeExit : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return true;});values.push(2);return true;});values.push(1);return false;}); while(await p){} assert.sameValue(values[1],2); $DONE();"# = some true := by kernel_rfl
theorem callbackBeforeExitWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return true;});values.push(2);return true;});values.push(1);return false;}); while(await p){} assert.sameValue(values[1],99); $DONE();"# = some false := by kernel_rfl
theorem replaceOnce : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,2); $DONE();"# = some true := by kernel_rfl
theorem replaceOnceWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,1); $DONE();"# = some false := by kernel_rfl
theorem skippedSlot : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();"# = some true := by kernel_rfl
theorem skippedSlotWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,2); $DONE();"# = some false := by kernel_rfl
theorem ignoredResult : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values[2],3); $DONE();"# = some true := by kernel_rfl
theorem ignoredResultWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values[2],2); $DONE();"# = some false := by kernel_rfl
theorem fourSteps : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(4);return false;});values.push(3);return true;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values[3],4); $DONE();"# = some true := by kernel_rfl
theorem fourStepsWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(4);return false;});values.push(3);return true;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values[3],99); $DONE();"# = some false := by kernel_rfl
theorem fiveSteps : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(5);return false;});values.push(4);return true;});values.push(3);return true;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,5); $DONE();"# = some true := by kernel_rfl
theorem fiveStepsWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(5);return false;});values.push(4);return true;});values.push(3);return true;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,4); $DONE();"# = some false := by kernel_rfl
theorem readLatest : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(5);return true;});values.push(4);return true;});values.push(3);return false;});values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,4); $DONE();"# = some true := by kernel_rfl
theorem readLatestWrong : probe r#"var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(5);return true;});values.push(4);return true;});values.push(3);return false;});values.push(2);return false;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,5); $DONE();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleJobs.Loops.oneStep
#print axioms JsProof.Test262.ModuleJobs.Loops.oneStepWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.singleLength
#print axioms JsProof.Test262.ModuleJobs.Loops.singleLengthWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.pendingExit
#print axioms JsProof.Test262.ModuleJobs.Loops.pendingExitWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.callbackBeforeExit
#print axioms JsProof.Test262.ModuleJobs.Loops.callbackBeforeExitWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.replaceOnce
#print axioms JsProof.Test262.ModuleJobs.Loops.replaceOnceWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.skippedSlot
#print axioms JsProof.Test262.ModuleJobs.Loops.skippedSlotWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.ignoredResult
#print axioms JsProof.Test262.ModuleJobs.Loops.ignoredResultWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.fourSteps
#print axioms JsProof.Test262.ModuleJobs.Loops.fourStepsWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.fiveSteps
#print axioms JsProof.Test262.ModuleJobs.Loops.fiveStepsWrong
#print axioms JsProof.Test262.ModuleJobs.Loops.readLatest
#print axioms JsProof.Test262.ModuleJobs.Loops.readLatestWrong

end JsProof.Test262.ModuleJobs.Loops
