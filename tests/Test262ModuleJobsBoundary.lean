import Test262ModuleJobs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJobs.Boundary

theorem reject_raceWithMissingHelper : probe false "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');" = none := by kernel_rfl
theorem reject_loopWithExtraHelper : probe true "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_sameSlot : probe true "var expected=['T','A']; var expected=[]; Promise.resolve(1).then(()=>expected.push('T')).then(()=>{assert.compareArray(expected,expected);}).then($DONE,$DONE); await 0;expected.push('A');" = none := by kernel_rfl
theorem reject_wrongReceiver : probe true "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>expected.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');" = none := by kernel_rfl
theorem reject_wrongExpected : probe true "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,actual);}).then($DONE,$DONE); await 0;actual.push('A');" = none := by kernel_rfl
theorem reject_shadowHarness : probe true "var expected=['T','A']; var assert=[]; Promise.resolve(1).then(()=>assert.push('T')).then(()=>{assert.compareArray(assert,expected);}).then($DONE,$DONE); await 0;assert.push('A');" = none := by kernel_rfl
theorem reject_newlineArrow : probe true "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()\n=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');" = none := by kernel_rfl
theorem reject_noRejectionHandler : probe true "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE); await 0;actual.push('A');" = none := by kernel_rfl
theorem reject_trailingJob : probe true "var expected=['T','A']; var actual=[]; Promise.resolve(1).then(()=>actual.push('T')).then(()=>{assert.compareArray(actual,expected);}).then($DONE,$DONE); await 0;actual.push('A');$DONE();" = none := by kernel_rfl
theorem reject_wrongSlot : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await q){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_blockBody : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){break;} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_newlineReturn : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return\nfalse;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_liveForever : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return true;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_duplicateSignal : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();$DONE();" = none := by kernel_rfl
theorem reject_oneAlias : probe false "var p=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p.push(3);return false;});p.push(2);return true;});p.push(1);return true;}); while(await p){} assert.sameValue(p.length,3); $DONE();" = none := by kernel_rfl
theorem reject_missingClose : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){ assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_declaredTwice : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});var p;values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_wrongAwait : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(p){} assert.sameValue(values.length,3); $DONE();" = none := by kernel_rfl
theorem reject_earlyTermination : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values.length,3);" = none := by kernel_rfl
theorem reject_nonNumericKey : probe false "var values=[]; var p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{p=Promise.resolve().then(()=>{values.push(3);return false;});values.push(2);return true;});values.push(1);return true;}); while(await p){} assert.sameValue(values['0'],3); $DONE();" = none := by kernel_rfl

def trace (steps : List ModuleAsync.Update) (budget : Nat) : Option (List Sample) := do
  let s ← seed ⟨"p",steps,[]⟩
  let (xs,_) ← repeatWhile "p" budget s
  return xs

def replacements : List ModuleAsync.Update := [⟨1,true⟩,⟨2,true⟩,⟨3,false⟩]

-- Replacement 2 has already installed 3 before 1 resumes the loop.
theorem reRead : trace replacements 2 = some [(2,true),(6,false)] := by kernel_rfl
theorem short : trace replacements 1 = none := by kernel_rfl
theorem pending : trace [⟨1,true⟩] 32 = none := by kernel_rfl
theorem early : trace [⟨1,false⟩,⟨2,true⟩] 1 = some [(2,false)] := by kernel_rfl

#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_raceWithMissingHelper
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_loopWithExtraHelper
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_sameSlot
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_wrongReceiver
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_wrongExpected
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_shadowHarness
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_newlineArrow
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_noRejectionHandler
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_trailingJob
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_wrongSlot
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_blockBody
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_newlineReturn
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_liveForever
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_duplicateSignal
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_oneAlias
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_missingClose
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_declaredTwice
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_wrongAwait
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_earlyTermination
#print axioms JsProof.Test262.ModuleJobs.Boundary.reject_nonNumericKey
#print axioms JsProof.Test262.ModuleJobs.Boundary.reRead
#print axioms JsProof.Test262.ModuleJobs.Boundary.short
#print axioms JsProof.Test262.ModuleJobs.Boundary.pending
#print axioms JsProof.Test262.ModuleJobs.Boundary.early

end JsProof.Test262.ModuleJobs.Boundary
