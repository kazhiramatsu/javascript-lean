import Test262ModuleLocal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleLocal.Controls

private def probe (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let ss ← parse ts
  return check ss

-- compareModules runs both sides of these pairs with the pinned harness.
theorem receiver : probe r#"assert.sameValue(this, undefined);"# = some true := by kernel_rfl
theorem receiverWrong : probe r#"assert.sameValue(this, globalThis);"# = some false := by kernel_rfl
theorem global : probe r#"assert.notSameValue(this, globalThis);"# = some true := by kernel_rfl
theorem globalWrong : probe r#"assert.notSameValue(this, undefined);"# = some false := by kernel_rfl
theorem before : probe r#"assert.sameValue(x, undefined); var x = 3;"# = some true := by kernel_rfl
theorem beforeWrong : probe r#"assert.sameValue(x, 3); var x = 3;"# = some false := by kernel_rfl
theorem varValue : probe r#"var x; x = 7; assert.sameValue(x, 7);"# = some true := by kernel_rfl
theorem varValueWrong : probe r#"var x; x = 7; assert.sameValue(x, undefined);"# = some false := by kernel_rfl
theorem varPrior : probe r#"x = 7; var x; assert.sameValue(x, 7);"# = some true := by kernel_rfl
theorem varPriorWrong : probe r#"x = 7; var x; assert.sameValue(x, undefined);"# = some false := by kernel_rfl
theorem varShadow : probe r#"var __proto__ = 2; assert.sameValue(Object.hasOwn(globalThis, '__proto__'), false);"# = some true := by kernel_rfl
theorem varShadowWrong : probe r#"var __proto__ = 2; assert.sameValue(Object.hasOwn(globalThis, '__proto__'), true);"# = some false := by kernel_rfl
theorem shadowHoist : probe r#"assert.sameValue(__proto__, undefined); var __proto__;"# = some true := by kernel_rfl
theorem shadowHoistWrong : probe r#"assert.sameValue(__proto__, globalThis.__proto__); var __proto__;"# = some false := by kernel_rfl
theorem inherited : probe r#"var __proto__ = null; assert.sameValue(globalThis.__proto__, Object.getPrototypeOf(globalThis));"# = some true := by kernel_rfl
theorem inheritedWrong : probe r#"var __proto__ = null; assert.sameValue(globalThis.__proto__, null);"# = some false := by kernel_rfl
theorem rebind : probe r#"let __proto__ = false; __proto__ = 3; assert.sameValue(__proto__, 3);"# = some true := by kernel_rfl
theorem rebindWrong : probe r#"let __proto__ = false; __proto__ = 3; assert.sameValue(__proto__, false);"# = some false := by kernel_rfl
theorem constant : probe r#"const __proto__ = 'local'; assert.notSameValue(globalThis.__proto__, __proto__);"# = some true := by kernel_rfl
theorem constantWrong : probe r#"const __proto__ = 'local'; assert.sameValue(globalThis.__proto__, __proto__);"# = some false := by kernel_rfl
theorem declaration : probe r#"let x; assert.sameValue(x, undefined);"# = some true := by kernel_rfl
theorem declarationWrong : probe r#"let x; assert.sameValue(x, null);"# = some false := by kernel_rfl
theorem earlierExport : probe r#"export { x as answer }; let x = 3; x = 4; assert.sameValue(x, 4);"# = some true := by kernel_rfl
theorem earlierExportWrong : probe r#"export { x as answer }; let x = 3; x = 4; assert.sameValue(x, 3);"# = some false := by kernel_rfl
theorem twoBindings : probe r#"export const a = 7; export let b = a; b = 8; assert.sameValue(a, 7);"# = some true := by kernel_rfl
theorem twoBindingsWrong : probe r#"export const a = 7; export let b = a; b = 8; assert.sameValue(a, 8);"# = some false := by kernel_rfl
theorem defaultName : probe r#"var x = 0; export {x as default}; x = 1; assert.sameValue(x, 1);"# = some true := by kernel_rfl
theorem defaultNameWrong : probe r#"var x = 0; export {x as default}; x = 1; assert.sameValue(x, 0);"# = some false := by kernel_rfl
theorem nameInGlobal : probe r#"export var x = globalThis; assert.sameValue(Object.hasOwn(globalThis, 'x'), false);"# = some true := by kernel_rfl
theorem nameInGlobalWrong : probe r#"export var x = globalThis; assert.sameValue(Object.hasOwn(globalThis, 'x'), true);"# = some false := by kernel_rfl
theorem noDirective : probe r#"export {}; assert.sameValue(this, undefined, 'module');"# = some true := by kernel_rfl
theorem noDirectiveWrong : probe r#"export {}; assert.notSameValue(this, undefined, 'module');"# = some false := by kernel_rfl
theorem overwritten : probe r#"var x = 2; let y = x; x = undefined; assert.sameValue(y, 2);"# = some true := by kernel_rfl
theorem overwrittenWrong : probe r#"var x = 2; let y = x; x = undefined; assert.sameValue(y, x);"# = some false := by kernel_rfl
theorem aliases : probe r#"export var x = 17; export { x as v }; assert.sameValue(x, 17);"# = some true := by kernel_rfl
theorem aliasesWrong : probe r#"export var x = 17; export { x as v }; assert.sameValue(x, 16);"# = some false := by kernel_rfl

-- A rejected transition or an unsupported source earns no proof.
theorem rejectTdz : probe r#"assert.sameValue(x, undefined); let x = 1;"# = some false := by kernel_rfl
theorem rejectImmutable : probe r#"const x = true; x = false;"# = some false := by kernel_rfl
theorem rejectSelf : probe r#"let x = x;"# = some false := by kernel_rfl
theorem rejectEarly : probe r#"x = 1; let x;"# = some false := by kernel_rfl
theorem rejectMissing : probe r#"var i = x;"# = some false := by kernel_rfl
theorem rejectSyntax : probe r#"const x;"# = none := by kernel_rfl
theorem rejectReserved : probe r#"let await = 3;"# = none := by kernel_rfl
theorem rejectRepeated : probe r#"var x; let x;"# = none := by kernel_rfl
theorem rejectDuplicate : probe r#"let x = 1; export {x}; export {x};"# = none := by kernel_rfl
theorem rejectUnbound : probe r#"export {missing};"# = none := by kernel_rfl
theorem rejectStrict : probe r#"var arguments = 4;"# = none := by kernel_rfl
theorem rejectImported : probe r#"import {x} from './x.js';"# = none := by kernel_rfl
theorem rejectTrailing : probe r#"var x = 4; assert.sameValue(x, 4); throw 0;"# = none := by kernel_rfl
theorem rejectShadow : probe r#"let assert = 1;"# = none := by kernel_rfl
theorem rejectOwnGlobal : probe r#"assert.sameValue(Object.hasOwn(globalThis, 'Object'), false);"# = none := by kernel_rfl
theorem rejectComment : probe r#"assert.sameValue(this, undefined); /*"# = none := by kernel_rfl

end JsProof.Test262.ModuleLocal.Controls

#print axioms JsProof.Test262.ModuleLocal.Controls.receiver
#print axioms JsProof.Test262.ModuleLocal.Controls.receiverWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.global
#print axioms JsProof.Test262.ModuleLocal.Controls.globalWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.before
#print axioms JsProof.Test262.ModuleLocal.Controls.beforeWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.varValue
#print axioms JsProof.Test262.ModuleLocal.Controls.varValueWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.varPrior
#print axioms JsProof.Test262.ModuleLocal.Controls.varPriorWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.varShadow
#print axioms JsProof.Test262.ModuleLocal.Controls.varShadowWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.shadowHoist
#print axioms JsProof.Test262.ModuleLocal.Controls.shadowHoistWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.inherited
#print axioms JsProof.Test262.ModuleLocal.Controls.inheritedWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.rebind
#print axioms JsProof.Test262.ModuleLocal.Controls.rebindWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.constant
#print axioms JsProof.Test262.ModuleLocal.Controls.constantWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.declaration
#print axioms JsProof.Test262.ModuleLocal.Controls.declarationWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.earlierExport
#print axioms JsProof.Test262.ModuleLocal.Controls.earlierExportWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.twoBindings
#print axioms JsProof.Test262.ModuleLocal.Controls.twoBindingsWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.defaultName
#print axioms JsProof.Test262.ModuleLocal.Controls.defaultNameWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.nameInGlobal
#print axioms JsProof.Test262.ModuleLocal.Controls.nameInGlobalWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.noDirective
#print axioms JsProof.Test262.ModuleLocal.Controls.noDirectiveWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.overwritten
#print axioms JsProof.Test262.ModuleLocal.Controls.overwrittenWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.aliases
#print axioms JsProof.Test262.ModuleLocal.Controls.aliasesWrong
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectTdz
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectImmutable
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectSelf
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectEarly
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectMissing
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectSyntax
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectReserved
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectRepeated
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectDuplicate
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectUnbound
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectStrict
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectImported
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectTrailing
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectShadow
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectOwnGlobal
#print axioms JsProof.Test262.ModuleLocal.Controls.rejectComment
