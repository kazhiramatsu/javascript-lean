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
theorem loopShadow : probe r#"var x = 4; for await (let x of [await 9]) { assert.sameValue(x, 9); break; } assert.sameValue(x, 4);"# = some true := by kernel_rfl
theorem loopShadowWrong : probe r#"var x = 4; for await (let x of [await 9]) { assert.sameValue(x, 9); break; } assert.sameValue(x, 9);"# = some false := by kernel_rfl
theorem hoisted : probe r#"assert.sameValue(await x, undefined); export var x = 1;"# = some true := by kernel_rfl
theorem hoistedWrong : probe r#"assert.sameValue(await x, 1); export var x = 1;"# = some false := by kernel_rfl
theorem inheritedName : probe r#"export let __proto__ = await 3; assert.sameValue(__proto__, 3);"# = some true := by kernel_rfl
theorem inheritedNameWrong : probe r#"export let __proto__ = await 3; assert.sameValue(__proto__, undefined);"# = some false := by kernel_rfl
theorem pattern : probe r#"export var { x = await 3 } = {}; assert.sameValue(x, 3);"# = some true := by kernel_rfl
theorem patternWrong : probe r#"export var { x = await 3 } = {}; assert.sameValue(x, undefined);"# = some false := by kernel_rfl
theorem heritage : probe r#"function f() { return function() {}; } export class C extends f(await 1) {}; assert.sameValue(await C, C);"# = some true := by kernel_rfl
theorem heritageWrong : probe r#"function f() { return function() {}; } export class C extends f(await 1) {}; assert.sameValue(await C, f);"# = some false := by kernel_rfl
theorem hoistedFactory : probe r#"export class C extends f(await 1) {} function f() { return function() {}; } assert.notSameValue(C, f);"# = some true := by kernel_rfl
theorem hoistedFactoryWrong : probe r#"export class C extends f(await 1) {} function f() { return function() {}; } assert.notSameValue(C, C);"# = some false := by kernel_rfl
theorem regexp : probe r#"var x = await /3/; assert.sameValue(await x, x);"# = some true := by kernel_rfl
theorem regexpWrong : probe r#"var x = await /3/; assert.sameValue(await x, /3/);"# = some false := by kernel_rfl
theorem template : probe r#"assert.sameValue(await ``, '');"# = some true := by kernel_rfl
theorem templateWrong : probe r#"assert.sameValue(await ``, 'x');"# = some false := by kernel_rfl
theorem method : probe r#"const x = await { function() {} }; assert.sameValue(await x, x);"# = some true := by kernel_rfl
theorem methodWrong : probe r#"const x = await { function() {} }; assert.sameValue(await x, {});"# = some false := by kernel_rfl
theorem yieldingCatch : probe r#"let e = await 3; try { throw await 1; } catch(e) { assert.sameValue(e, 1); } assert.sameValue(e, 3);"# = some true := by kernel_rfl
theorem yieldingCatchWrong : probe r#"let e = await 3; try { throw await 1; } catch(e) { assert.sameValue(e, 1); } assert.sameValue(e, 1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwait.Controls.loopShadow
#print axioms JsProof.Test262.ModuleAwait.Controls.loopShadowWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.hoisted
#print axioms JsProof.Test262.ModuleAwait.Controls.hoistedWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.inheritedName
#print axioms JsProof.Test262.ModuleAwait.Controls.inheritedNameWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.pattern
#print axioms JsProof.Test262.ModuleAwait.Controls.patternWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.heritage
#print axioms JsProof.Test262.ModuleAwait.Controls.heritageWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.hoistedFactory
#print axioms JsProof.Test262.ModuleAwait.Controls.hoistedFactoryWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.regexp
#print axioms JsProof.Test262.ModuleAwait.Controls.regexpWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.template
#print axioms JsProof.Test262.ModuleAwait.Controls.templateWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.method
#print axioms JsProof.Test262.ModuleAwait.Controls.methodWrong
#print axioms JsProof.Test262.ModuleAwait.Controls.yieldingCatch
#print axioms JsProof.Test262.ModuleAwait.Controls.yieldingCatchWrong

end JsProof.Test262.ModuleAwait.Controls
