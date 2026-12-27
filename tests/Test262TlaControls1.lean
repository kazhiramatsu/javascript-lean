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
theorem skippedElse : probe r#"if (await []) { assert.sameValue(await null, null); } else { throw 1; }"# = some true := by kernel_rfl
theorem skippedElseWrong : probe r#"if (await []) { assert.sameValue(await null, undefined); } else { throw 1; }"# = some false := by kernel_rfl
theorem skippedThen : probe r#"if (await '') { throw await 1; } else { assert.sameValue(await true, true); }"# = some true := by kernel_rfl
theorem skippedThenWrong : probe r#"if (await '') { throw await 1; } else { assert.sameValue(await true, false); }"# = some false := by kernel_rfl
theorem whileGuard : probe r#"while (await {}) { assert.sameValue(await 1, 1); break; }"# = some true := by kernel_rfl
theorem whileGuardWrong : probe r#"while (await {}) { assert.sameValue(await 1, 2); break; }"# = some false := by kernel_rfl
theorem neverUpdate : probe r#"for (await 0; await true; await Promise.reject(2)) { assert.sameValue(await 1, 1); break; }"# = some true := by kernel_rfl
theorem neverUpdateWrong : probe r#"for (await 0; await true; await Promise.reject(2)) { assert.sameValue(await 1, 2); break; }"# = some false := by kernel_rfl
theorem loopVar : probe r#"for (var x of [await 9]) { break; } assert.sameValue(x, 9);"# = some true := by kernel_rfl
theorem loopVarWrong : probe r#"for (var x of [await 9]) { break; } assert.sameValue(x, '0');"# = some false := by kernel_rfl
theorem key : probe r#"var x; for (x in [await 9]) { break; } assert.sameValue(x, '0');"# = some true := by kernel_rfl
theorem keyWrong : probe r#"var x; for (x in [await 9]) { break; } assert.sameValue(x, 9);"# = some false := by kernel_rfl
theorem asyncValue : probe r#"for await (const x of [Promise.resolve(6)]) { assert.sameValue(x, 6); break; }"# = some true := by kernel_rfl
theorem asyncValueWrong : probe r#"for await (const x of [Promise.resolve(6)]) { assert.sameValue(x, 7); break; }"# = some false := by kernel_rfl
theorem asyncClose : probe r#"var x; for await (x of [await 6]) { await 1; break; } assert.sameValue(x, 6);"# = some true := by kernel_rfl
theorem asyncCloseWrong : probe r#"var x; for await (x of [await 6]) { await 1; break; } assert.sameValue(x, 1);"# = some false := by kernel_rfl
theorem iterationCatch : probe r#"try { for await (let x of [Promise.reject(6)]) { throw 1; break; } } catch(e) { assert.sameValue(e, 6); }"# = some true := by kernel_rfl
theorem iterationCatchWrong : probe r#"try { for await (let x of [Promise.reject(6)]) { throw 1; break; } } catch(e) { assert.sameValue(e, 1); }"# = some false := by kernel_rfl
theorem bodyThrow : probe r#"try { for await (let x of [await 6]) { throw await x; break; } } catch(e) { assert.sameValue(e, 6); }"# = some true := by kernel_rfl
theorem bodyThrowWrong : probe r#"try { for await (let x of [await 6]) { throw await x; break; } } catch(e) { assert.sameValue(e, 1); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwait.Controls.skippedElse
#print axioms JsProof.Test262.ModuleAwait.Controls.skippedElseWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.skippedThen
#print axioms JsProof.Test262.ModuleAwait.Controls.skippedThenWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.whileGuard
#print axioms JsProof.Test262.ModuleAwait.Controls.whileGuardWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.neverUpdate
#print axioms JsProof.Test262.ModuleAwait.Controls.neverUpdateWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.loopVar
#print axioms JsProof.Test262.ModuleAwait.Controls.loopVarWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.key
#print axioms JsProof.Test262.ModuleAwait.Controls.keyWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.asyncValue
#print axioms JsProof.Test262.ModuleAwait.Controls.asyncValueWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.asyncClose
#print axioms JsProof.Test262.ModuleAwait.Controls.asyncCloseWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.iterationCatch
#print axioms JsProof.Test262.ModuleAwait.Controls.iterationCatchWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.bodyThrow
#print axioms JsProof.Test262.ModuleAwait.Controls.bodyThrowWrong

end JsProof.Test262.ModuleAwait.Controls
