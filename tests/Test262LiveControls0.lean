import Test262LiveProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleLive.Controls

theorem liveDefault : probe [⟨"./root.js",r#"import f from "./a.mjs"; assert.sameValue(f(),1); assert.sameValue(f,2);"#⟩, ⟨"./a.mjs",r#"export default function f(){ f=2; return 1; }"#⟩] = some true := by kernel_rfl

theorem liveDefaultWrong : probe [⟨"./root.js",r#"import f from "./a.mjs"; assert.sameValue(f(),1); assert.sameValue(f,1);"#⟩, ⟨"./a.mjs",r#"export default function f(){ f=2; return 1; }"#⟩] = some false := by kernel_rfl

theorem liveRenamed : probe [⟨"./root.js",r#"import {x as one,x as two,write} from "./a.mjs"; assert.sameValue(one,1); assert.sameValue(write(),3); assert.sameValue(two,2);"#⟩, ⟨"./a.mjs",r#"export let x=1; export function write(){ x=2; return 3; }"#⟩] = some true := by kernel_rfl

theorem liveRenamedWrong : probe [⟨"./root.js",r#"import {x as one,x as two,write} from "./a.mjs"; assert.sameValue(one,1); assert.sameValue(write(),3); assert.sameValue(two,1);"#⟩, ⟨"./a.mjs",r#"export let x=1; export function write(){ x=2; return 3; }"#⟩] = some false := by kernel_rfl

theorem liveClosure : probe [⟨"./root.js",r#"import {update,x as y} from "./a.mjs"; let x=11; assert.sameValue(update(),0); assert.sameValue(y,6); assert.sameValue(x,11);"#⟩, ⟨"./a.mjs",r#"export let x=5; export function update(){ x=6; return 0; }"#⟩] = some true := by kernel_rfl

theorem liveClosureWrong : probe [⟨"./root.js",r#"import {update,x as y} from "./a.mjs"; let x=11; assert.sameValue(update(),0); assert.sameValue(y,6); assert.sameValue(x,6);"#⟩, ⟨"./a.mjs",r#"export let x=5; export function update(){ x=6; return 0; }"#⟩] = some false := by kernel_rfl

theorem liveTdz : probe [⟨"./root.js",r#"import {x as imported} from "./root.js"; assert.throws(ReferenceError,function(){typeof imported;}); export let x=4; assert.sameValue(imported,4);"#⟩] = some true := by kernel_rfl

theorem liveTdzWrong : probe [⟨"./root.js",r#"import {x as imported} from "./root.js"; assert.throws(ReferenceError,function(){typeof imported;}); export let x=4; assert.sameValue(imported,undefined);"#⟩] = some false := by kernel_rfl

theorem liveImmutable : probe [⟨"./root.js",r#"import {x} from "./a.mjs"; assert.throws(TypeError,function(){x=null;});"#⟩, ⟨"./a.mjs",r#"export let x=1;"#⟩] = some true := by kernel_rfl

theorem liveImmutableWrong : probe [⟨"./root.js",r#"import {x} from "./a.mjs"; assert.throws(ReferenceError,function(){x=null;});"#⟩, ⟨"./a.mjs",r#"export let x=1;"#⟩] = some false := by kernel_rfl

theorem liveCycle : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export var x=8; assert.sameValue(y,undefined);"#⟩, ⟨"./a.mjs",r#"import {x} from "./root.js"; export const y=x;"#⟩] = some true := by kernel_rfl

theorem liveCycleWrong : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export var x=8; assert.sameValue(y,8);"#⟩, ⟨"./a.mjs",r#"import {x} from "./root.js"; export const y=x;"#⟩] = some false := by kernel_rfl

theorem liveCycleTdz : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export const x=9; assert.sameValue(y,3);"#⟩, ⟨"./a.mjs",r#"import {x} from "./root.js"; assert.throws(ReferenceError,function(){x;}); export const y=3;"#⟩] = some true := by kernel_rfl

theorem liveCycleTdzWrong : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export const x=9; assert.sameValue(y,9);"#⟩, ⟨"./a.mjs",r#"import {x} from "./root.js"; assert.throws(ReferenceError,function(){x;}); export const y=3;"#⟩] = some false := by kernel_rfl

theorem liveHoisted : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export function f(){return 7;} assert.sameValue(y,7);"#⟩, ⟨"./a.mjs",r#"import {f} from "./root.js"; export const y=f();"#⟩] = some true := by kernel_rfl

theorem liveHoistedWrong : probe [⟨"./root.js",r#"import {y} from "./a.mjs"; export function f(){return 7;} assert.sameValue(y,undefined);"#⟩, ⟨"./a.mjs",r#"import {f} from "./root.js"; export const y=f();"#⟩] = some false := by kernel_rfl

theorem liveExpression : probe [⟨"./root.js",r#"import f from "./root.js"; assert.throws(ReferenceError,function(){f;}); export default (function f(){return 8;}); assert.sameValue(f.name,"f");"#⟩] = some true := by kernel_rfl

theorem liveExpressionWrong : probe [⟨"./root.js",r#"import f from "./root.js"; assert.throws(ReferenceError,function(){f;}); export default (function f(){return 8;}); assert.sameValue(f.name,"default");"#⟩] = some false := by kernel_rfl

theorem liveClass : probe [⟨"./root.js",r#"import c from "./root.js"; export default class { valueOf(){return 9;} } assert.sameValue(c.name,"default"); assert.sameValue(new c().valueOf(),9);"#⟩] = some true := by kernel_rfl

theorem liveClassWrong : probe [⟨"./root.js",r#"import c from "./root.js"; export default class { valueOf(){return 9;} } assert.sameValue(c.name,"default"); assert.sameValue(new c().valueOf(),0);"#⟩] = some false := by kernel_rfl

end JsProof.Test262.ModuleLive.Controls

#print axioms JsProof.Test262.ModuleLive.Controls.liveDefault
#print axioms JsProof.Test262.ModuleLive.Controls.liveDefaultWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveRenamed
#print axioms JsProof.Test262.ModuleLive.Controls.liveRenamedWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveClosure
#print axioms JsProof.Test262.ModuleLive.Controls.liveClosureWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveTdz
#print axioms JsProof.Test262.ModuleLive.Controls.liveTdzWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveImmutable
#print axioms JsProof.Test262.ModuleLive.Controls.liveImmutableWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveCycle
#print axioms JsProof.Test262.ModuleLive.Controls.liveCycleWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveCycleTdz
#print axioms JsProof.Test262.ModuleLive.Controls.liveCycleTdzWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveHoisted
#print axioms JsProof.Test262.ModuleLive.Controls.liveHoistedWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveExpression
#print axioms JsProof.Test262.ModuleLive.Controls.liveExpressionWrong
#print axioms JsProof.Test262.ModuleLive.Controls.liveClass
#print axioms JsProof.Test262.ModuleLive.Controls.liveClassWrong
