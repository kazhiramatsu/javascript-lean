import Test262ModuleTree
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree.Boundary

theorem reject_duplicateDeclaration : probe [⟨"./root.js",r#"var v;var v;await 1;assert.sameValue(v,undefined);$DONE();"#⟩] = none := by kernel_rfl
theorem reject_shadowPromise : probe [⟨"./root.js",r#"var Promise; await 0; assert.sameValue(Promise,undefined); $DONE();"#⟩] = none := by kernel_rfl
theorem reject_shadowAssert : probe [⟨"./root.js",r#"var assert; await 0; assert.sameValue(assert,undefined); $DONE();"#⟩] = none := by kernel_rfl
theorem reject_missing : probe [⟨"./root.js",r#"import {v} from './a.js'; await 1; assert.sameValue(v,1); $DONE();"#⟩] = none := by kernel_rfl
theorem reject_unbound : probe [⟨"./root.js",r#"import {v} from './a.js'; await 1; assert.sameValue(v,1); $DONE();"#⟩, ⟨"./a.js",r#"export const w=1;"#⟩] = none := by kernel_rfl
theorem reject_foreign : probe [⟨"./root.js",r#"import './a.js'; await 1; assert.sameValue(x,1); $DONE();"#⟩, ⟨"./a.js",r#"export const x=1;"#⟩] = none := by kernel_rfl
theorem reject_cycle : probe [⟨"./root.js",r#"import './a.js'; var a=0; await 1; assert.sameValue(a,0); $DONE();"#⟩, ⟨"./a.js",r#"import './root.js';"#⟩] = none := by kernel_rfl
theorem reject_extra : probe [⟨"./root.js",r#"var a=0; await 1; assert.sameValue(a,0); $DONE();"#⟩, ⟨"./a.js",r#"export const x=1;"#⟩] = none := by kernel_rfl
theorem reject_notAnAssertion : probe [⟨"./root.js",r#"await 1; $DONE();"#⟩] = none := by kernel_rfl
theorem reject_unreported : probe [⟨"./root.js",r#"var x; await 1; assert.sameValue(x,undefined);"#⟩] = none := by kernel_rfl
theorem reject_childDone : probe [⟨"./root.js",r#"import a from './a.js'; assert.sameValue(a,3);"#⟩, ⟨"./a.js",r#"export default await 3; $DONE();"#⟩] = none := by kernel_rfl
theorem reject_twoSignals : probe [⟨"./root.js",r#"var x; await 1; assert.sameValue(x,undefined); $DONE(); $DONE();"#⟩] = none := by kernel_rfl
theorem reject_dangling : probe [⟨"./root.js",r#"import a from './a.js'; assert(a instanceof Promise); $DONE();"#⟩, ⟨"./a.js",r#"await 1; export default Promise.reject('leaked');"#⟩] = none := by kernel_rfl
theorem reject_exportRejection : probe [⟨"./root.js",r#"import './a.js'; await 2; var v=1; assert.sameValue(v,1); $DONE();"#⟩, ⟨"./a.js",r#"export default await Promise.reject(3);"#⟩] = none := by kernel_rfl
theorem reject_writeThroughAlias : probe [⟨"./root.js",r#"import {x} from './a.js'; Promise.resolve().then(()=>x=1); await 1; assert.sameValue(x,1); $DONE();"#⟩, ⟨"./a.js",r#"export const x=0;"#⟩] = none := by kernel_rfl
theorem reject_throwInstead : probe [⟨"./root.js",r#"import x from './a.js'; assert.sameValue(await x,null); $DONE();"#⟩, ⟨"./a.js",r#"export default Promise.reject(1);"#⟩] = none := by kernel_rfl
theorem reject_unknownTdz : probe [⟨"./root.js",r#"await 1;assert.throws(ReferenceError,function(){mystery;});$DONE();"#⟩] = none := by kernel_rfl
theorem reject_noAsync : probe [⟨"./root.js",r#"var a=1; assert.sameValue(a,1); $DONE();"#⟩] = none := by kernel_rfl
theorem reject_trailing : probe [⟨"./root.js",r#"var a=1; await 1; assert.sameValue(a,1); $DONE(); break;"#⟩] = none := by kernel_rfl
theorem reject_unsafeKey : probe [⟨"./root.js",r#"globalThis.__proto__=true; await 1; var a=1; assert.sameValue(a,1); $DONE();"#⟩] = none := by kernel_rfl

#print axioms JsProof.Test262.ModuleTree.Boundary.reject_duplicateDeclaration
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_shadowPromise
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_shadowAssert
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_missing
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_unbound
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_foreign
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_cycle
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_extra
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_notAnAssertion
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_unreported
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_childDone
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_twoSignals
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_dangling
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_exportRejection
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_writeThroughAlias
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_throwInstead
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_unknownTdz
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_noAsync
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_trailing
#print axioms JsProof.Test262.ModuleTree.Boundary.reject_unsafeKey

end JsProof.Test262.ModuleTree.Boundary
