import Test262ModuleJSON
import Test262Reflexivity

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON.Boundary

theorem noAssertion : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem defaultMiss : probe .plain [⟨"./root.js",r#"import {wrong as x} from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem typeMissing : probe .plain [⟨"./root.js",r#"import x from './lib.json';assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem wrongType : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'text'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem bareType : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:json};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem unknownExtra : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {attrs:'other',type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem duplicateType : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {'type':'json',type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem quotedKey : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {'type':'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = some true := by kernel_rfl
theorem duplicateName : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem duplicateSource : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem shadow : probe .plain [⟨"./root.js",r#"import assert from './lib.json' with {type:'json'};assert.sameValue(assert,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem ctorShadow : probe .plain [⟨"./root.js",r#"import Array from './lib.json' with {type:'json'};assert(Array.isArray(Array));"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem noRebind : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x=1;assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem sourceSuffix : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);throw 1;"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem wrongSpecifier : probe .plain [⟨"./root.js",r#"import x from './lib.js' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem otherFile : probe .plain [⟨"./root.js",r#"import x from './else.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem parent : probe .plain [⟨"./root.js",r#"import x from '../lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem alias : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import y from './other.json' with {type:'json'};assert.sameValue(x,y);"#⟩, ⟨"./lib.json",r#"{}"#⟩, ⟨"./other.json",r#"{}"#⟩] = some false := by kernel_rfl
theorem duplicateKey : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x.a,4);assert.sameValue(Object.getOwnPropertyNames(x).length,1);"#⟩, ⟨"./lib.json",r#"{"a":1,"a":4}"#⟩] = some true := by kernel_rfl
theorem preventSetter : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x.__proto__=null;assert.sameValue(x.a,4);"#⟩, ⟨"./lib.json",r#"{"a":4}"#⟩] = none := by kernel_rfl
theorem filterMissing : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x.y,null);"#⟩, ⟨"./lib.json",r#"{}"#⟩] = none := by kernel_rfl
theorem noLength : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x.length=1;assert.sameValue(x.length,1);"#⟩, ⟨"./lib.json",r#"[]"#⟩] = none := by kernel_rfl
theorem silent : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};x.x=1;"#⟩, ⟨"./lib.json",r#"{}"#⟩] = none := by kernel_rfl
theorem extraReaction : probe .asynchronous [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem staticWrong : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,2);assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem asyncMissing : probe .asynchronous [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};import('./lib.json').then(function(m){assert.sameValue(m.default,x);}).then($DONE,$DONE);"#⟩, ⟨"./lib.json",r#"1"#⟩] = none := by kernel_rfl
theorem invalid0 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"01"#⟩] = none := by kernel_rfl
theorem invalid1 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"+1"#⟩] = none := by kernel_rfl
theorem invalid2 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"-.1"#⟩] = none := by kernel_rfl
theorem invalid3 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1."#⟩] = none := by kernel_rfl
theorem invalid4 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1e+"#⟩] = none := by kernel_rfl
theorem invalid5 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"-"#⟩] = none := by kernel_rfl
theorem invalid6 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1 2"#⟩] = none := by kernel_rfl
theorem invalid7 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1/*foo*/"#⟩] = none := by kernel_rfl
theorem invalid8 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"/*x*/1"#⟩] = none := by kernel_rfl
theorem invalid9 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"NaN"#⟩] = none := by kernel_rfl
theorem invalid10 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"Infinity"#⟩] = none := by kernel_rfl
theorem invalid11 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"undefined"#⟩] = none := by kernel_rfl
theorem invalid12 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"1n"#⟩] = none := by kernel_rfl
theorem invalid13 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"[1,]"#⟩] = none := by kernel_rfl
theorem invalid14 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"[1,,2]"#⟩] = none := by kernel_rfl
theorem invalid15 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"{'x':1}"#⟩] = none := by kernel_rfl
theorem invalid16 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"{"x":1,}"#⟩] = none := by kernel_rfl
theorem invalid17 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"{x:1}"#⟩] = none := by kernel_rfl
theorem invalid18 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"'x'"#⟩] = none := by kernel_rfl
theorem invalid19 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""a
b""#⟩] = none := by kernel_rfl
theorem invalid20 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\x41""#⟩] = none := by kernel_rfl
theorem invalid21 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\u{41}""#⟩] = none := by kernel_rfl
theorem invalid22 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\v""#⟩] = none := by kernel_rfl
theorem invalid23 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\0""#⟩] = none := by kernel_rfl
theorem invalid24 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\01""#⟩] = none := by kernel_rfl
theorem invalid25 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\q""#⟩] = none := by kernel_rfl
theorem invalid26 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#""\uABC""#⟩] = none := by kernel_rfl
theorem invalid27 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"#"#⟩] = none := by kernel_rfl
theorem invalid28 : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#" 1"#⟩] = none := by kernel_rfl
theorem quotedEscapes : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,'A');"#⟩, ⟨"./lib.json",r#""\u0041""#⟩] = some true := by kernel_rfl
theorem nonBmp : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,'🧭');"#⟩, ⟨"./lib.json",r#""🧭""#⟩] = some true := by kernel_rfl
theorem pair : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,'🧭');"#⟩, ⟨"./lib.json",r#""\ud83e\udded""#⟩] = some true := by kernel_rfl
theorem lone : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,'\uD800');"#⟩, ⟨"./lib.json",r#""\ud800""#⟩] = some true := by kernel_rfl
theorem signedExp : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,-0);"#⟩, ⟨"./lib.json",r#"-0E+7"#⟩] = some true := by kernel_rfl
theorem jsonSpace : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,1);"#⟩, ⟨"./lib.json",r#"
  1	 "#⟩] = some true := by kernel_rfl
theorem mismatch : probe .plain [⟨"./root.js",r#"import x from './lib.json' with {type:'json'};assert.sameValue(x,true);"#⟩, ⟨"./lib.json",r#"false"#⟩] = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleJSON.Boundary.noAssertion
#print axioms JsProof.Test262.ModuleJSON.Boundary.defaultMiss
#print axioms JsProof.Test262.ModuleJSON.Boundary.typeMissing
#print axioms JsProof.Test262.ModuleJSON.Boundary.wrongType
#print axioms JsProof.Test262.ModuleJSON.Boundary.bareType
#print axioms JsProof.Test262.ModuleJSON.Boundary.unknownExtra
#print axioms JsProof.Test262.ModuleJSON.Boundary.duplicateType
#print axioms JsProof.Test262.ModuleJSON.Boundary.quotedKey
#print axioms JsProof.Test262.ModuleJSON.Boundary.duplicateName
#print axioms JsProof.Test262.ModuleJSON.Boundary.duplicateSource
#print axioms JsProof.Test262.ModuleJSON.Boundary.shadow
#print axioms JsProof.Test262.ModuleJSON.Boundary.ctorShadow
#print axioms JsProof.Test262.ModuleJSON.Boundary.noRebind
#print axioms JsProof.Test262.ModuleJSON.Boundary.sourceSuffix
#print axioms JsProof.Test262.ModuleJSON.Boundary.wrongSpecifier
#print axioms JsProof.Test262.ModuleJSON.Boundary.otherFile
#print axioms JsProof.Test262.ModuleJSON.Boundary.parent
#print axioms JsProof.Test262.ModuleJSON.Boundary.alias
#print axioms JsProof.Test262.ModuleJSON.Boundary.duplicateKey
#print axioms JsProof.Test262.ModuleJSON.Boundary.preventSetter
#print axioms JsProof.Test262.ModuleJSON.Boundary.filterMissing
#print axioms JsProof.Test262.ModuleJSON.Boundary.noLength
#print axioms JsProof.Test262.ModuleJSON.Boundary.silent
#print axioms JsProof.Test262.ModuleJSON.Boundary.extraReaction
#print axioms JsProof.Test262.ModuleJSON.Boundary.staticWrong
#print axioms JsProof.Test262.ModuleJSON.Boundary.asyncMissing
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid0
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid1
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid2
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid3
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid4
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid5
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid6
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid7
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid8
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid9
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid10
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid11
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid12
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid13
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid14
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid15
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid16
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid17
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid18
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid19
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid20
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid21
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid22
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid23
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid24
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid25
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid26
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid27
#print axioms JsProof.Test262.ModuleJSON.Boundary.invalid28
#print axioms JsProof.Test262.ModuleJSON.Boundary.quotedEscapes
#print axioms JsProof.Test262.ModuleJSON.Boundary.nonBmp
#print axioms JsProof.Test262.ModuleJSON.Boundary.pair
#print axioms JsProof.Test262.ModuleJSON.Boundary.lone
#print axioms JsProof.Test262.ModuleJSON.Boundary.signedExp
#print axioms JsProof.Test262.ModuleJSON.Boundary.jsonSpace
#print axioms JsProof.Test262.ModuleJSON.Boundary.mismatch

end JsProof.Test262.ModuleJSON.Boundary
