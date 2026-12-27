import Test262ModuleNamesPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleNames.Controls

theorem defaultByName : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export {"default" as "d"} from "./a.js"; assert.sameValue(ns.d, 3);"#⟩, ⟨"./a.js",r#"var a=3; export {a as "default"};"#⟩] = some true := by kernel_rfl

theorem defaultByNameWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export {"default" as "d"} from "./a.js"; assert.notSameValue(ns.d, 3);"#⟩, ⟨"./a.js",r#"var a=3; export {a as "default"};"#⟩] = some false := by kernel_rfl

theorem noStarDefault : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.js"; assert.sameValue(ns.default, undefined);"#⟩, ⟨"./a.js",r#"var a=3; export {a as "default"};"#⟩] = some true := by kernel_rfl

theorem noStarDefaultWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.js"; assert.notSameValue(ns.default, undefined);"#⟩, ⟨"./a.js",r#"var a=3; export {a as "default"};"#⟩] = some false := by kernel_rfl

theorem relativeOrder : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var y=2; export {y as "a-b"}; globalThis.captured=y; y=6; assert.sameValue(ns["a-b"], 6);"#⟩] = some true := by kernel_rfl

theorem relativeOrderWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var y=2; export {y as "a-b"}; globalThis.captured=y; y=6; assert.notSameValue(ns["a-b"], 6);"#⟩] = some false := by kernel_rfl

theorem capturedValue : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var y=2; export {y as "a-b"}; globalThis.captured=y; y=6; assert.sameValue(globalThis.captured, 2);"#⟩] = some true := by kernel_rfl

theorem capturedValueWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; var y=2; export {y as "a-b"}; globalThis.captured=y; y=6; assert.notSameValue(globalThis.captured, 2);"#⟩] = some false := by kernel_rfl

theorem globalChange : probe [⟨"./root.js",r#"import * as ns from "./a.js"; globalThis.myMoon=ns; assert.sameValue(globalThis.myMoon, ns);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some true := by kernel_rfl

theorem globalChangeWrong : probe [⟨"./root.js",r#"import * as ns from "./a.js"; globalThis.myMoon=ns; assert.notSameValue(globalThis.myMoon, ns);"#⟩, ⟨"./a.js",r#"function f() {} export { f as "🌙", f }; globalThis.myMoon = f;"#⟩] = some false := by kernel_rfl

theorem numericIndex : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=7; export {x as "12"}; assert.sameValue(ns[12], 7);"#⟩] = some true := by kernel_rfl

theorem numericIndexWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=7; export {x as "12"}; assert.notSameValue(ns[12], 7);"#⟩] = some false := by kernel_rfl

theorem zeroPrefix : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "00"}; assert.sameValue(ns[0], undefined);"#⟩] = some true := by kernel_rfl

theorem zeroPrefixWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "00"}; assert.notSameValue(ns[0], undefined);"#⟩] = some false := by kernel_rfl

theorem absentDelete : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "0"}; assert.sameValue(delete ns[1], true);"#⟩] = some true := by kernel_rfl

theorem absentDeleteWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "0"}; assert.notSameValue(delete ns[1], true);"#⟩] = some false := by kernel_rfl

theorem reflectStringKeySet : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "b"}; assert.sameValue(Reflect.set(ns, "b", 1), false);"#⟩] = some true := by kernel_rfl

theorem reflectStringKeySetWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "b"}; assert.notSameValue(Reflect.set(ns, "b", 1), false);"#⟩] = some false := by kernel_rfl

theorem reflectDelete : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "b"}; assert.sameValue(Reflect.deleteProperty(ns, "b"), false);"#⟩] = some true := by kernel_rfl

theorem reflectDeleteWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; let x=1; export {x as "b"}; assert.notSameValue(Reflect.deleteProperty(ns, "b"), false);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleNames.Controls

#print axioms JsProof.Test262.ModuleNames.Controls.defaultByName
#print axioms JsProof.Test262.ModuleNames.Controls.defaultByNameWrong
#print axioms JsProof.Test262.ModuleNames.Controls.noStarDefault
#print axioms JsProof.Test262.ModuleNames.Controls.noStarDefaultWrong
#print axioms JsProof.Test262.ModuleNames.Controls.relativeOrder
#print axioms JsProof.Test262.ModuleNames.Controls.relativeOrderWrong
#print axioms JsProof.Test262.ModuleNames.Controls.capturedValue
#print axioms JsProof.Test262.ModuleNames.Controls.capturedValueWrong
#print axioms JsProof.Test262.ModuleNames.Controls.globalChange
#print axioms JsProof.Test262.ModuleNames.Controls.globalChangeWrong
#print axioms JsProof.Test262.ModuleNames.Controls.numericIndex
#print axioms JsProof.Test262.ModuleNames.Controls.numericIndexWrong
#print axioms JsProof.Test262.ModuleNames.Controls.zeroPrefix
#print axioms JsProof.Test262.ModuleNames.Controls.zeroPrefixWrong
#print axioms JsProof.Test262.ModuleNames.Controls.absentDelete
#print axioms JsProof.Test262.ModuleNames.Controls.absentDeleteWrong
#print axioms JsProof.Test262.ModuleNames.Controls.reflectStringKeySet
#print axioms JsProof.Test262.ModuleNames.Controls.reflectStringKeySetWrong
#print axioms JsProof.Test262.ModuleNames.Controls.reflectDelete
#print axioms JsProof.Test262.ModuleNames.Controls.reflectDeleteWrong
