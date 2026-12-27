import Test262ModuleBindingsProbe
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings.Boundary

theorem rawEmpty : rawCheck [⟨"./root.js",r#"#!
/* hi */"#⟩] = true := by kernel_rfl
theorem rawMissing : rawCheck [⟨"./root.js",r#""#⟩] = false := by kernel_rfl
theorem rawSpace : rawCheck [⟨"./root.js",r#" #!
"#⟩] = false := by kernel_rfl
theorem rawExecutable : rawCheck [⟨"./root.js",r#"#!
let x=1;"#⟩] = false := by kernel_rfl
theorem rawExtra : rawCheck [⟨"./root.js",r#"#!
"#⟩,⟨"./lib.js",r#""#⟩] = false := by kernel_rfl
theorem rawNested : rawCheck [⟨"./root.js",r#"#!
#!
"#⟩] = false := by kernel_rfl
theorem otherFormat : check [⟨"./root.js",r#"import x from './lib.json';"#⟩] = false := by kernel_rfl
theorem unsupported : check [⟨"./root.js",r#"void 0;"#⟩] = false := by kernel_rfl
theorem sameName : check [⟨"./root.js",r#"var x; var x;"#⟩] = true := by kernel_rfl
theorem twoLoops : check [⟨"./root.js",r#"for(var x;false;){}for(var x;false;){}"#⟩] = true := by kernel_rfl
theorem notLoop : check [⟨"./root.js",r#"for(var x;true;){}for(var x;false;){}"#⟩] = false := by kernel_rfl
theorem loopAssignment : check [⟨"./root.js",r#"for(var x;false;x=1){}var x;"#⟩] = false := by kernel_rfl
theorem noLocal : check [⟨"./root.js",r#"export default function(){}f.x=1;"#⟩] = false := by kernel_rfl
theorem differentLocal : check [⟨"./root.js",r#"export default function f(){}g.x=1;"#⟩] = false := by kernel_rfl
theorem wrongName : check [⟨"./root.js",r#"export default function f(){}f.name=1;"#⟩] = false := by kernel_rfl
theorem protoSetter : check [⟨"./root.js",r#"export default function f(){}f.__proto__=null;"#⟩] = false := by kernel_rfl
theorem prototype : check [⟨"./root.js",r#"export default function f(){}f.prototype=1;"#⟩] = false := by kernel_rfl
theorem cold : check [⟨"./root.js",r#"export default function f(){}f.x=1;"#⟩] = true := by kernel_rfl
theorem asyncLine : check [⟨"./root.js",r#"export default async
function f(){}f.x=1;"#⟩] = false := by kernel_rfl
theorem doubleWrite : check [⟨"./root.js",r#"export default function f(){}f.x=1;f.x=2;"#⟩] = false := by kernel_rfl
theorem shadowed : check [⟨"./root.js",r#"export const results=[];try{x;}catch(x){results.push(x.name,typeof x);}"#⟩] = false := by kernel_rfl
theorem wrongTypeof : check [⟨"./root.js",r#"export const results=[];try{x;}catch(e){results.push(e.name,typeof y);}"#⟩] = false := by kernel_rfl
theorem tdz : check [⟨"./root.js",r#"export const results=[];try{x;}catch(e){results.push(e.name,typeof x);}let x=1;"#⟩] = false := by kernel_rfl
theorem realRead : check [⟨"./root.js",r#"export const results=[];var x;try{x;}catch(e){results.push(e.name,typeof x);}"#⟩] = false := by kernel_rfl
theorem hasGlobal : check [⟨"./root.js",r#"export const results=[];try{Math;}catch(e){results.push(e.name,typeof Math);}"#⟩] = false := by kernel_rfl
theorem noLog : check [⟨"./root.js",r#"try{x;}catch(e){results.push(e.name,typeof x);}"#⟩] = false := by kernel_rfl
theorem misspelled : check [⟨"./root.js",r#"export const results=[];try{x;}catch(e){results.push(e.message,typeof x);}"#⟩] = false := by kernel_rfl
theorem noMarkerLeak : check [⟨"./root.js",r#"export const results=[];assert.sameValue(results,undefined);"#⟩] = false := by kernel_rfl
theorem noImportLeak : check [⟨"./root.js",r#"import {results} from './lib.js';assert.sameValue(results,undefined);"#⟩,⟨"./lib.js",r#"export const results=[];"#⟩] = false := by kernel_rfl
theorem liveArray : check [⟨"./root.js",r#"import {results} from './lib.js';try{x;}catch(e){results.push(e.name,typeof x);}assert.sameValue(results.length,2);"#⟩,⟨"./lib.js",r#"export const results=[];"#⟩] = true := by kernel_rfl
theorem wrongOrder : check [⟨"./root.js",r#"import {results} from './lib.js';assert.sameValue(results[0],'undefined');"#⟩,⟨"./lib.js",r#"export const results=[];try{x;}catch(e){results.push(e.name,typeof x);}"#⟩] = false := by kernel_rfl
theorem indirectTDZ : check [⟨"./root.js",r#"import './lib.js';export const x=1;"#⟩,⟨"./lib.js",r#"import {x} from './root.js';export const results=[];try{x;}catch(e){results.push(e.name,typeof x);}"#⟩] = false := by kernel_rfl
theorem wrongExpect : check [⟨"./root.js",r#"assert.throws(TypeError,function(){missing;});"#⟩] = false := by kernel_rfl
theorem undefinedGlobal : check [⟨"./root.js",r#"assert.throws(ReferenceError,function(){undefined;});"#⟩] = false := by kernel_rfl
theorem arrayAbsent : check [⟨"./root.js",r#"assert.sameValue(results.length,0);export const results=[];"#⟩] = false := by kernel_rfl
theorem unresolved : check [⟨"./root.js",r#"import {absent} from './lib.js';"#⟩,⟨"./lib.js",r#"export const results=[];"#⟩] = false := by kernel_rfl
theorem memberAlias : check [⟨"./root.js",r#"var v={x:true};export default 'x' in v;import v from './root.js';assert.sameValue(v,true);"#⟩] = false := by kernel_rfl

#print axioms JsProof.Test262.ModuleBindings.Boundary.rawEmpty
#print axioms JsProof.Test262.ModuleBindings.Boundary.rawMissing
#print axioms JsProof.Test262.ModuleBindings.Boundary.rawSpace
#print axioms JsProof.Test262.ModuleBindings.Boundary.rawExecutable
#print axioms JsProof.Test262.ModuleBindings.Boundary.rawExtra
#print axioms JsProof.Test262.ModuleBindings.Boundary.rawNested
#print axioms JsProof.Test262.ModuleBindings.Boundary.otherFormat
#print axioms JsProof.Test262.ModuleBindings.Boundary.unsupported
#print axioms JsProof.Test262.ModuleBindings.Boundary.sameName
#print axioms JsProof.Test262.ModuleBindings.Boundary.twoLoops
#print axioms JsProof.Test262.ModuleBindings.Boundary.notLoop
#print axioms JsProof.Test262.ModuleBindings.Boundary.loopAssignment
#print axioms JsProof.Test262.ModuleBindings.Boundary.noLocal
#print axioms JsProof.Test262.ModuleBindings.Boundary.differentLocal
#print axioms JsProof.Test262.ModuleBindings.Boundary.wrongName
#print axioms JsProof.Test262.ModuleBindings.Boundary.protoSetter
#print axioms JsProof.Test262.ModuleBindings.Boundary.prototype
#print axioms JsProof.Test262.ModuleBindings.Boundary.cold
#print axioms JsProof.Test262.ModuleBindings.Boundary.asyncLine
#print axioms JsProof.Test262.ModuleBindings.Boundary.doubleWrite
#print axioms JsProof.Test262.ModuleBindings.Boundary.shadowed
#print axioms JsProof.Test262.ModuleBindings.Boundary.wrongTypeof
#print axioms JsProof.Test262.ModuleBindings.Boundary.tdz
#print axioms JsProof.Test262.ModuleBindings.Boundary.realRead
#print axioms JsProof.Test262.ModuleBindings.Boundary.hasGlobal
#print axioms JsProof.Test262.ModuleBindings.Boundary.noLog
#print axioms JsProof.Test262.ModuleBindings.Boundary.misspelled
#print axioms JsProof.Test262.ModuleBindings.Boundary.noMarkerLeak
#print axioms JsProof.Test262.ModuleBindings.Boundary.noImportLeak
#print axioms JsProof.Test262.ModuleBindings.Boundary.liveArray
#print axioms JsProof.Test262.ModuleBindings.Boundary.wrongOrder
#print axioms JsProof.Test262.ModuleBindings.Boundary.indirectTDZ
#print axioms JsProof.Test262.ModuleBindings.Boundary.wrongExpect
#print axioms JsProof.Test262.ModuleBindings.Boundary.undefinedGlobal
#print axioms JsProof.Test262.ModuleBindings.Boundary.arrayAbsent
#print axioms JsProof.Test262.ModuleBindings.Boundary.unresolved
#print axioms JsProof.Test262.ModuleBindings.Boundary.memberAlias

end JsProof.Test262.ModuleBindings.Boundary
