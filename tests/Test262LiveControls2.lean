import Test262LiveProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleLive.Controls

theorem reject_absent : check [⟨"./root.js",r#"import {x} from "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export const y=1;"#⟩] = false := by kernel_rfl

theorem reject_missingSource : check [⟨"./root.js",r#"import "./a.mjs";"#⟩] = false := by kernel_rfl

theorem reject_extraSource : check [⟨"./root.js",r#"export var y;"#⟩, ⟨"./a.mjs",r#";"#⟩] = false := by kernel_rfl

theorem reject_duplicate : check [⟨"./root.js",r#"export const x=1; import {x} from "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export let x=2;"#⟩] = false := by kernel_rfl

theorem reject_twice : check [⟨"./root.js",r#"export const x=1; export {x};"#⟩] = false := by kernel_rfl

theorem reject_lexical : check [⟨"./root.js",r#"let a=1; const a=2;"#⟩] = false := by kernel_rfl

theorem reject_unknownExport : check [⟨"./root.js",r#"export {x};"#⟩] = false := by kernel_rfl

theorem reject_const : check [⟨"./root.js",r#"export const x;"#⟩] = false := by kernel_rfl

theorem reject_early : check [⟨"./root.js",r#"export default (function x(){ x=4; return 3; });"#⟩] = false := by kernel_rfl

theorem reject_newLine : check [⟨"./root.js",r#"export function f(){return /*
*/ 1;}"#⟩] = false := by kernel_rfl

theorem reject_shadow : check [⟨"./root.js",r#"let assert=5;"#⟩] = false := by kernel_rfl

theorem reject_malformed : check [⟨"./root.js",r#"import {"x"} from "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export var x;"#⟩] = false := by kernel_rfl

theorem reject_keyword : check [⟨"./root.js",r#"import {if} from "./a.mjs";"#⟩, ⟨"./a.mjs",r#"var x;export {x as if};"#⟩] = false := by kernel_rfl

theorem reject_indirect : check [⟨"./root.js",r#"export {x} from "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export {x} from "./root.js";"#⟩] = false := by kernel_rfl

theorem reject_outside : check [⟨"./root.js",r#"import "../a.js";"#⟩] = false := by kernel_rfl

theorem reject_embedded : check [⟨"./root.js",r#"import "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export const x=1; unexpected();"#⟩] = false := by kernel_rfl

theorem reject_missingBody : check [⟨"./root.js",r#"import "./a.mjs";"#⟩, ⟨"./a.mjs",r#"export class D"#⟩] = false := by kernel_rfl

theorem reject_privateKey : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert("*namespace*" in ns);"#⟩] = false := by kernel_rfl

theorem reject_undefined : check [⟨"./root.js",r#"import {x} from "./a.mjs"; assert.sameValue(x,undefined);"#⟩, ⟨"./a.mjs",r#"export const x=1;"#⟩] = false := by kernel_rfl

theorem reject_prototype : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert("toString" in ns);"#⟩] = false := by kernel_rfl

theorem reject_alias : check [⟨"./root.js",r#"import {x as y} from "./root.js"; export var x=0; y=1;"#⟩] = false := by kernel_rfl

theorem reject_ignored : check [⟨"./root.js",r#"import "./a.mjs";"#⟩, ⟨"./a.mjs",r#"const x=0;x=1;"#⟩] = false := by kernel_rfl

theorem reject_caughtMissing : check [⟨"./root.js",r#"assert.throws(TypeError,function(){unknown=1;});"#⟩] = false := by kernel_rfl

theorem reject_uncaught : check [⟨"./root.js",r#"import "./a.mjs";export let x=1;"#⟩, ⟨"./a.mjs",r#"import {x} from "./root.js"; let y=x;"#⟩] = false := by kernel_rfl

theorem reject_empty : check [⟨"./root.js",r#"import {x} from "./root.js"; export * from "./a.mjs"; export * from "./b.js";"#⟩, ⟨"./a.mjs",r#"export var x=1;"#⟩, ⟨"./b.js",r#"export var x=1;"#⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleLive.Controls

#print axioms JsProof.Test262.ModuleLive.Controls.reject_absent
#print axioms JsProof.Test262.ModuleLive.Controls.reject_missingSource
#print axioms JsProof.Test262.ModuleLive.Controls.reject_extraSource
#print axioms JsProof.Test262.ModuleLive.Controls.reject_duplicate
#print axioms JsProof.Test262.ModuleLive.Controls.reject_twice
#print axioms JsProof.Test262.ModuleLive.Controls.reject_lexical
#print axioms JsProof.Test262.ModuleLive.Controls.reject_unknownExport
#print axioms JsProof.Test262.ModuleLive.Controls.reject_const
#print axioms JsProof.Test262.ModuleLive.Controls.reject_early
#print axioms JsProof.Test262.ModuleLive.Controls.reject_newLine
#print axioms JsProof.Test262.ModuleLive.Controls.reject_shadow
#print axioms JsProof.Test262.ModuleLive.Controls.reject_malformed
#print axioms JsProof.Test262.ModuleLive.Controls.reject_keyword
#print axioms JsProof.Test262.ModuleLive.Controls.reject_indirect
#print axioms JsProof.Test262.ModuleLive.Controls.reject_outside
#print axioms JsProof.Test262.ModuleLive.Controls.reject_embedded
#print axioms JsProof.Test262.ModuleLive.Controls.reject_missingBody
#print axioms JsProof.Test262.ModuleLive.Controls.reject_privateKey
#print axioms JsProof.Test262.ModuleLive.Controls.reject_undefined
#print axioms JsProof.Test262.ModuleLive.Controls.reject_prototype
#print axioms JsProof.Test262.ModuleLive.Controls.reject_alias
#print axioms JsProof.Test262.ModuleLive.Controls.reject_ignored
#print axioms JsProof.Test262.ModuleLive.Controls.reject_caughtMissing
#print axioms JsProof.Test262.ModuleLive.Controls.reject_uncaught
#print axioms JsProof.Test262.ModuleLive.Controls.reject_empty
