import Test262TlaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAwait.Controls

private def probe (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let p ← parse ts
  match ← execute p with
  | (.fulfilled (.scalar .undef),_) => return true
  | (.rejected (.testError _),_) => return false
  | _ => none

-- Each negative control must reach Test262Error, including after await.
theorem moduleReceiver : probe r#"assert.sameValue(await this, undefined);"# = some true := by kernel_rfl
theorem moduleReceiverWrong : probe r#"assert.sameValue(await this, null);"# = some false := by kernel_rfl
theorem nested : probe r#"assert.sameValue(await await await 3, 3);"# = some true := by kernel_rfl
theorem nestedWrong : probe r#"assert.sameValue(await await await 3, 4);"# = some false := by kernel_rfl
theorem same : probe r#"let x = await []; assert.sameValue(await x, x);"# = some true := by kernel_rfl
theorem sameWrong : probe r#"let x = await []; assert.sameValue(await x, []);"# = some false := by kernel_rfl
theorem fresh : probe r#"const x = await {}; assert.notSameValue(x, await {});"# = some true := by kernel_rfl
theorem freshWrong : probe r#"const x = await {}; assert.notSameValue(x, x);"# = some false := by kernel_rfl
theorem executor : probe r#"assert.sameValue(await new Promise(function(done, fail) { done(7); }), 7);"# = some true := by kernel_rfl
theorem executorWrong : probe r#"assert.sameValue(await new Promise(function(done, fail) { done(7); }), 0);"# = some false := by kernel_rfl
theorem executorReject : probe r#"try { await new Promise(function(ok, fail) { fail(8); }); } catch (e) { assert.sameValue(e, 8); }"# = some true := by kernel_rfl
theorem executorRejectWrong : probe r#"try { await new Promise(function(ok, fail) { fail(8); }); } catch (e) { assert.sameValue(e, 9); }"# = some false := by kernel_rfl
theorem native : probe r#"const p = Promise.resolve(5); assert.sameValue(await p, 5);"# = some true := by kernel_rfl
theorem nativeWrong : probe r#"const p = Promise.resolve(5); assert.sameValue(await p, p);"# = some false := by kernel_rfl
theorem catchValue : probe r#"try { await Promise.reject('reason'); } catch (e) { assert.sameValue(await e, 'reason'); }"# = some true := by kernel_rfl
theorem catchValueWrong : probe r#"try { await Promise.reject('reason'); } catch (e) { assert.sameValue(await e, undefined); }"# = some false := by kernel_rfl
theorem finallyValue : probe r#"try { try { throw await 4; } finally { throw await 5; } } catch(e) { assert.sameValue(e, 5); }"# = some true := by kernel_rfl
theorem finallyValueWrong : probe r#"try { try { throw await 4; } finally { throw await 5; } } catch(e) { assert.sameValue(e, 4); }"# = some false := by kernel_rfl
theorem finallyRethrow : probe r#"try { try { throw await 4; } finally { await 5; } } catch(e) { assert.sameValue(e, 4); }"# = some true := by kernel_rfl
theorem finallyRethrowWrong : probe r#"try { try { throw await 4; } finally { await 5; } } catch(e) { assert.sameValue(e, 5); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwait.Controls.moduleReceiver
#print axioms JsProof.Test262.ModuleAwait.Controls.moduleReceiverWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.nested
#print axioms JsProof.Test262.ModuleAwait.Controls.nestedWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.same
#print axioms JsProof.Test262.ModuleAwait.Controls.sameWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.fresh
#print axioms JsProof.Test262.ModuleAwait.Controls.freshWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.executor
#print axioms JsProof.Test262.ModuleAwait.Controls.executorWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.executorReject
#print axioms JsProof.Test262.ModuleAwait.Controls.executorRejectWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.native
#print axioms JsProof.Test262.ModuleAwait.Controls.nativeWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.catchValue
#print axioms JsProof.Test262.ModuleAwait.Controls.catchValueWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.finallyValue
#print axioms JsProof.Test262.ModuleAwait.Controls.finallyValueWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.finallyRethrow
#print axioms JsProof.Test262.ModuleAwait.Controls.finallyRethrowWrong

end JsProof.Test262.ModuleAwait.Controls
