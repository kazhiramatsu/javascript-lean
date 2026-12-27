import Test262ModuleNamesPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNames.Boundary

theorem reject_loneHigh : check [⟨"./root.js",r#"var x=1; export {x as "\uD83C"}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_loneLow : check [⟨"./root.js",r#"var x=1; export {x as "\uDF19"}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_wrongTail : check [⟨"./root.js",r#"var x=1; export {x as "\uD83Cx"}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_noBinding : check [⟨"./root.js",r#"export {a as "t"}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_localString : check [⟨"./root.js",r#"var x=1; export {"x" as y}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_quotedLocal : check [⟨"./root.js",r#"import {a as "x"} from "./a.js"; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_importNoAs : check [⟨"./root.js",r#"import {"a"} from "./a.js"; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_importNonWellFormed : check [⟨"./root.js",r#"import {"\udc00" as b} from "./a.js"; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_hole : check [⟨"./root.js",r#"import {"q" as x} from "./a.js"; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_duplicate : check [⟨"./root.js",r#"var x=1; export {x as "é", x as "\u00E9"}; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_duplicateDefault : check [⟨"./root.js",r#"var x=1; export {x as "default"}; export default 1; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_duplicateLocal : check [⟨"./root.js",r#"import {a as x} from "./a.js"; var x=1; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_missing : check [⟨"./root.js",r#"export * as "x" from "./a.js"; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_internal : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert.sameValue(ns["*namespace*"],ns);"#⟩] = false := by kernel_rfl

theorem reject_internalImport : check [⟨"./root.js",r#"import {"*namespace*" as ns} from "./root.js"; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_notAStar : check [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.js"; assert.sameValue(ns["*"],ns);"#⟩, ⟨"./a.js",r#"export var a=4;"#⟩] = false := by kernel_rfl

theorem reject_reservedName : check [⟨"./root.js",r#"let globalThis = 0; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_reservedAssert : check [⟨"./root.js",r#"var assert=1; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_hostChange : check [⟨"./root.js",r#"var x=1; globalThis.__proto__ = x; assert.sameValue(1,1);"#⟩] = false := by kernel_rfl

theorem reject_hostRead : check [⟨"./root.js",r#"assert.sameValue(globalThis.Array,undefined);"#⟩] = false := by kernel_rfl

theorem reject_wrongReceiver : check [⟨"./root.js",r#"var ns=4; assert.throws(TypeError,()=>{ns[0]=1;});"#⟩] = false := by kernel_rfl

theorem reject_unterminated : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert.sameValue(ns.x, undefined); {"#⟩] = false := by kernel_rfl

theorem reject_ambiguousKey : check [⟨"./root.js",r#"import {"🌙" as y} from "./a.js"; assert.sameValue(1,1);"#⟩, ⟨"./a.js",r#"export * from "./b.js"; export * from "./c.js";"#⟩, ⟨"./b.js",r#"var x=1; export {x as "🌙"};"#⟩, ⟨"./c.js",r#"var x=1; export {x as "🌙"};"#⟩] = false := by kernel_rfl

theorem reject_noObservation : check [⟨"./root.js",r#"var x=1; export {x as "n"};"#⟩] = false := by kernel_rfl

theorem reject_malformed : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert.throws(TypeError,()=>{ns[0]=1;}); &"#⟩] = false := by kernel_rfl

theorem reject_leadingZero : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert.sameValue(ns[00],undefined);"#⟩] = false := by kernel_rfl

theorem reject_leadingBang : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert(!0 in ns);"#⟩] = false := by kernel_rfl

theorem reject_missingBrace : check [⟨"./root.js",r#"import * as ns from "./root.js"; assert.sameValue(ns[0],undefined); export {"#⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleNames.Boundary

#print axioms JsProof.Test262.ModuleNames.Boundary.reject_loneHigh
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_loneLow
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_wrongTail
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_noBinding
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_localString
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_quotedLocal
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_importNoAs
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_importNonWellFormed
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_hole
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_duplicate
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_duplicateDefault
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_duplicateLocal
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_missing
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_internal
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_internalImport
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_notAStar
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_reservedName
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_reservedAssert
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_hostChange
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_hostRead
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_wrongReceiver
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_unterminated
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_ambiguousKey
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_noObservation
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_malformed
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_leadingZero
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_leadingBang
#print axioms JsProof.Test262.ModuleNames.Boundary.reject_missingBrace
