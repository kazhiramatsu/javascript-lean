import Test262ModuleNamesPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNames.Controls

theorem lunar : probe [⟨"./root.js",r#"import * as ns from "./a.js"; assert.sameValue(ns["\uD83C\uDF19"], globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem lunarWrong : probe [⟨"./root.js",r#"import * as ns from "./a.js"; assert.notSameValue(ns["\uD83C\uDF19"], globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem lunarBraced : probe [⟨"./root.js",r#"import {"\u{1F319}" as y} from "./a.js"; assert.sameValue(y, globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem lunarBracedWrong : probe [⟨"./root.js",r#"import {"\u{1F319}" as y} from "./a.js"; assert.notSameValue(y, globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem lunarLocal : probe [⟨"./root.js",r#"import {f, "🌙" as y} from "./a.js"; assert.sameValue(y, f);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem lunarLocalWrong : probe [⟨"./root.js",r#"import {f, "🌙" as y} from "./a.js"; assert.notSameValue(y, f);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem moonViaSpace : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as "🌙" from "./a.js"; assert.sameValue(ns["🌙"]["🌙"], globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem moonViaSpaceWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as "🌙" from "./a.js"; assert.notSameValue(ns["🌙"]["🌙"], globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem emptyKey : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=7; export {v as ""}; assert.sameValue(ns[""], 7);"#⟩] = some true := by kernel_rfl

theorem emptyKeyWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=7; export {v as ""}; assert.notSameValue(ns[""], 7);"#⟩] = some false := by kernel_rfl

theorem starKey : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=4; export {v as "*"}; assert.sameValue(ns["*"], 4);"#⟩] = some true := by kernel_rfl

theorem starKeyWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=4; export {v as "*"}; assert.notSameValue(ns["*"], 4);"#⟩] = some false := by kernel_rfl

theorem namespaceKey : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=3; export {v as "*namespace*"}; assert.sameValue(ns["*namespace*"], 3);"#⟩] = some true := by kernel_rfl

theorem namespaceKeyWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const v=3; export {v as "*namespace*"}; assert.notSameValue(ns["*namespace*"], 3);"#⟩] = some false := by kernel_rfl

theorem namespaceExport : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as "*namespace*" from "./a.js"; assert.sameValue(ns["*namespace*"].f, globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem namespaceExportWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as "*namespace*" from "./a.js"; assert.notSameValue(ns["*namespace*"].f, globalThis.myMoon);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem hashTag : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const a=4; const b=2; export {a as '#b',b}; assert.sameValue(ns['#b'], 4);"#⟩] = some true := by kernel_rfl

theorem hashTagWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; const a=4; const b=2; export {a as '#b',b}; assert.notSameValue(ns['#b'], 4);"#⟩] = some false := by kernel_rfl

theorem compose : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var x=1; export {x as "é"}; assert.sameValue(ns["e\u0301"], undefined);"#⟩] = some true := by kernel_rfl

theorem composeWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var x=1; export {x as "é"}; assert.notSameValue(ns["e\u0301"], undefined);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleNames.Controls

#print axioms JsProof.Test262.ModuleNames.Controls.lunar
#print axioms JsProof.Test262.ModuleNames.Controls.lunarWrong
#print axioms JsProof.Test262.ModuleNames.Controls.lunarBraced
#print axioms JsProof.Test262.ModuleNames.Controls.lunarBracedWrong
#print axioms JsProof.Test262.ModuleNames.Controls.lunarLocal
#print axioms JsProof.Test262.ModuleNames.Controls.lunarLocalWrong
#print axioms JsProof.Test262.ModuleNames.Controls.moonViaSpace
#print axioms JsProof.Test262.ModuleNames.Controls.moonViaSpaceWrong
#print axioms JsProof.Test262.ModuleNames.Controls.emptyKey
#print axioms JsProof.Test262.ModuleNames.Controls.emptyKeyWrong
#print axioms JsProof.Test262.ModuleNames.Controls.starKey
#print axioms JsProof.Test262.ModuleNames.Controls.starKeyWrong
#print axioms JsProof.Test262.ModuleNames.Controls.namespaceKey
#print axioms JsProof.Test262.ModuleNames.Controls.namespaceKeyWrong
#print axioms JsProof.Test262.ModuleNames.Controls.namespaceExport
#print axioms JsProof.Test262.ModuleNames.Controls.namespaceExportWrong
#print axioms JsProof.Test262.ModuleNames.Controls.hashTag
#print axioms JsProof.Test262.ModuleNames.Controls.hashTagWrong
#print axioms JsProof.Test262.ModuleNames.Controls.compose
#print axioms JsProof.Test262.ModuleNames.Controls.composeWrong
