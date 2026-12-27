import Test262LiveProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleLive.Controls

theorem liveStatic : probe [⟨"./root.js",r#"import x from "./root.js"; export default class {static name(){return 13;}} assert.sameValue(x.name(),13);"#⟩] = some true := by kernel_rfl

theorem liveStaticWrong : probe [⟨"./root.js",r#"import x from "./root.js"; export default class {static name(){return 13;}} assert.sameValue(x.name(),12);"#⟩] = some false := by kernel_rfl

theorem liveGenerator : probe [⟨"./root.js",r#"import f from "./root.js"; assert.sameValue(f().next().value,7); export default function*(){return 7;} assert.sameValue(f.name,"default");"#⟩] = some true := by kernel_rfl

theorem liveGeneratorWrong : probe [⟨"./root.js",r#"import f from "./root.js"; assert.sameValue(f().next().value,7); export default function*(){return 7;} assert.sameValue(f.name,"f");"#⟩] = some false := by kernel_rfl

theorem liveIdentity : probe [⟨"./root.js",r#"import * as a from "./a.mjs"; import * as b from "./a.mjs"; import * as other from "./root.js"; assert.notSameValue(a,other); assert.sameValue(a,b);"#⟩, ⟨"./a.mjs",r#"export const x=1;"#⟩] = some true := by kernel_rfl

theorem liveIdentityWrong : probe [⟨"./root.js",r#"import * as a from "./a.mjs"; import * as b from "./a.mjs"; import * as other from "./root.js"; assert.notSameValue(a,other); assert.notSameValue(a,b);"#⟩, ⟨"./a.mjs",r#"export const x=1;"#⟩] = some false := by kernel_rfl

theorem liveStar : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; assert.sameValue(ns.x,3); assert.sameValue('default' in ns,false);"#⟩, ⟨"./a.mjs",r#"export default 1; export const x=3;"#⟩] = some true := by kernel_rfl

theorem liveStarWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; assert.sameValue(ns.x,3); assert.sameValue('default' in ns,true);"#⟩, ⟨"./a.mjs",r#"export default 1; export const x=3;"#⟩] = some false := by kernel_rfl

theorem liveExplicit : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; export var x=0; assert.sameValue(ns.x,0);"#⟩, ⟨"./a.mjs",r#"export const x=1;"#⟩] = some true := by kernel_rfl

theorem liveExplicitWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; export var x=0; assert.sameValue(ns.x,1);"#⟩, ⟨"./a.mjs",r#"export const x=1;"#⟩] = some false := by kernel_rfl

theorem liveAmbiguous : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; export * from "./b.js"; assert.sameValue(ns.x,undefined); assert.sameValue("x" in ns,false);"#⟩, ⟨"./a.mjs",r#"export var x=1;"#⟩, ⟨"./b.js",r#"export var x=1;"#⟩] = some true := by kernel_rfl

theorem liveAmbiguousWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * from "./a.mjs"; export * from "./b.js"; assert.sameValue(ns.x,undefined); assert.sameValue("x" in ns,true);"#⟩, ⟨"./a.mjs",r#"export var x=1;"#⟩, ⟨"./b.js",r#"export var x=1;"#⟩] = some false := by kernel_rfl

theorem liveNamespace : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as child from "./a.mjs"; assert.sameValue(ns.child.x,4);"#⟩, ⟨"./a.mjs",r#"export let x=4;"#⟩] = some true := by kernel_rfl

theorem liveNamespaceWrong : probe [⟨"./root.js",r#"import * as ns from "./root.js"; export * as child from "./a.mjs"; assert.sameValue(ns.child.x,undefined);"#⟩, ⟨"./a.mjs",r#"export let x=4;"#⟩] = some false := by kernel_rfl

theorem liveThrough : probe [⟨"./root.js",r#"import {finish as update,y} from "./b.js"; assert.sameValue(y,2); assert.sameValue(update(),1); assert.sameValue(y,9);"#⟩, ⟨"./a.mjs",r#"export let x=2; export function write(){x=9;return 1;}"#⟩, ⟨"./b.js",r#"import {x} from "./a.mjs"; export {x as y}; export {write as finish} from "./a.mjs";"#⟩] = some true := by kernel_rfl

theorem liveThroughWrong : probe [⟨"./root.js",r#"import {finish as update,y} from "./b.js"; assert.sameValue(y,2); assert.sameValue(update(),1); assert.sameValue(y,2);"#⟩, ⟨"./a.mjs",r#"export let x=2; export function write(){x=9;return 1;}"#⟩, ⟨"./b.js",r#"import {x} from "./a.mjs"; export {x as y}; export {write as finish} from "./a.mjs";"#⟩] = some false := by kernel_rfl

theorem liveOrder : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; import {old} from "./b.js"; export var count; export function inc(){count=1;return 0;} assert.sameValue(y,0);assert.sameValue(old,1);"#⟩, ⟨"./a.mjs",r#"import {inc} from "./root.js"; export let y=inc();"#⟩, ⟨"./b.js",r#"import {count} from "./root.js"; export var old=count;"#⟩] = some true := by kernel_rfl

theorem liveOrderWrong : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; import {old} from "./b.js"; export var count; export function inc(){count=1;return 0;} assert.sameValue(y,0);assert.sameValue(old,undefined);"#⟩, ⟨"./a.mjs",r#"import {inc} from "./root.js"; export let y=inc();"#⟩, ⟨"./b.js",r#"import {count} from "./root.js"; export var old=count;"#⟩] = some false := by kernel_rfl

theorem liveOnce : probe [⟨"./root.js",r#"import "./a.mjs"; import "./a.mjs"; import "./b.js"; export var count; export function mark(){count=1;return 0;} assert.sameValue(count,1);"#⟩, ⟨"./a.mjs",r#"import {count,mark} from "./root.js"; assert.sameValue(count,undefined); assert.sameValue(mark(),0);"#⟩, ⟨"./b.js",r#"import "./a.mjs";"#⟩] = some true := by kernel_rfl

theorem liveOnceWrong : probe [⟨"./root.js",r#"import "./a.mjs"; import "./a.mjs"; import "./b.js"; export var count; export function mark(){count=1;return 0;} assert.sameValue(count,2);"#⟩, ⟨"./a.mjs",r#"import {count,mark} from "./root.js"; assert.sameValue(count,undefined); assert.sameValue(mark(),0);"#⟩, ⟨"./b.js",r#"import "./a.mjs";"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleLive.Controls

#print axioms JsProof.Test262.ModuleLive.Controls.liveStatic
#print axioms JsProof.Test262.ModuleLive.Controls.liveStaticWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveGenerator
#print axioms JsProof.Test262.ModuleLive.Controls.liveGeneratorWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveIdentity
#print axioms JsProof.Test262.ModuleLive.Controls.liveIdentityWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveStar
#print axioms JsProof.Test262.ModuleLive.Controls.liveStarWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveExplicit
#print axioms JsProof.Test262.ModuleLive.Controls.liveExplicitWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveAmbiguous
#print axioms JsProof.Test262.ModuleLive.Controls.liveAmbiguousWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveNamespace
#print axioms JsProof.Test262.ModuleLive.Controls.liveNamespaceWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveThrough
#print axioms JsProof.Test262.ModuleLive.Controls.liveThroughWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveOrder
#print axioms JsProof.Test262.ModuleLive.Controls.liveOrderWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveOnce
#print axioms JsProof.Test262.ModuleLive.Controls.liveOnceWrong
