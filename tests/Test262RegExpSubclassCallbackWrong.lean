import Test262RegExpSubclassCallback
import Test262Reflexivity
import Lean.Elab.Term

/-! Executed examples in both modes. Retain the complete source,
and kernel-check the lexical, parsing and two evaluation phases
individually to bound kernel normalization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSubclassCallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

private theorem phased (source : String) (output : Bool) (t : Lex.Tokens × Program)
    (tokens : lexAll source = .ok t.1) (parsed : parse t.1 = some t.2)
    (plain : checkMode false t.2 = output) (strict : checkMode true t.2 = output) :
    checked source = some output := by
  rw [checked,tokens]
  dsimp only
  rw [parsed]
  dsimp only
  rw [check,plain,strict]
  cases output <;> rfl

elab "callbackControlWrong%" raw:str : term => do
  let .ok ts := lexAll raw.getString | throwError "unsupported callback syntax"
  let some p := parse ts | throwError "unsupported callback control"
  return Lean.toExpr (ts,p)

private def wrong_templateInput : Lex.Tokens × Program := callbackControlWrong% "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst t=(function(){return this;})();let calls;\nfunction getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}\nconst samples=[[\"(v)\",\"xv\",\"$1\",\"xv\"]];\nlet count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,\"g\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"v\",\"v\",1,thisValue]);\ncount+=1;}\nconst samplesSticky=[[\"(v)\",\"xv\",\"$1\",\"xv\"]];\ncount=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){\nconst searchValue=new RE(reStr,\"gy\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,0,`calls.length -- ${message}`);\ncount+=1;}"

theorem wrong_template : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const t=(function(){return this;})();let calls;
function getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}
const samples=[["(v)","xv","$1","xv"]];
let count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,"g"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"v","v",1,thisValue]);
count+=1;}
const samplesSticky=[["(v)","xv","$1","xv"]];
count=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){
const searchValue=new RE(reStr,"gy"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,0,`calls.length -- ${message}`);
count+=1;}"# = some false :=
  phased _ _ wrong_templateInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def wrong_positionInput : Lex.Tokens × Program := callbackControlWrong% "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst t=(function(){return this;})();let calls;\nfunction getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}\nconst samples=[[\"(v)\",\"xv\",\"$1\",\"x$1\"]];\nlet count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,\"g\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"v\",\"v\",0,thisValue]);\ncount+=1;}\nconst samplesSticky=[[\"(v)\",\"xv\",\"$1\",\"xv\"]];\ncount=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){\nconst searchValue=new RE(reStr,\"gy\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,0,`calls.length -- ${message}`);\ncount+=1;}"

theorem wrong_position : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const t=(function(){return this;})();let calls;
function getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}
const samples=[["(v)","xv","$1","x$1"]];
let count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,"g"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"v","v",0,thisValue]);
count+=1;}
const samplesSticky=[["(v)","xv","$1","xv"]];
count=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){
const searchValue=new RE(reStr,"gy"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,0,`calls.length -- ${message}`);
count+=1;}"# = some false :=
  phased _ _ wrong_positionInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def wrong_captureInput : Lex.Tokens × Program := callbackControlWrong% "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst t=(function(){return this;})();let calls;\nfunction getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}\nconst samples=[[\"b(c)\",\"bc!\",\"$&\",\"$&!\"]];\nlet count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,\"g\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"bc\",\"b\",0,thisValue]);\ncount+=1;}\nconst samplesSticky=[[\"b(c)\",\"bc!\",\"$$\",\"$$!\"]];\ncount=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){\nconst searchValue=new RE(reStr,\"gy\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"bc\",\"c\",0,thisValue]);\ncount+=1;}"

theorem wrong_capture : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const t=(function(){return this;})();let calls;
function getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}
const samples=[["b(c)","bc!","$&","$&!"]];
let count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,"g"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"bc","b",0,thisValue]);
count+=1;}
const samplesSticky=[["b(c)","bc!","$$","$$!"]];
count=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){
const searchValue=new RE(reStr,"gy"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"bc","c",0,thisValue]);
count+=1;}"# = some false :=
  phased _ _ wrong_captureInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def wrong_lateInput : Lex.Tokens × Program := callbackControlWrong% "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst t=(function(){return this;})();let calls;\nfunction getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}\nconst samples=[[\"b(c)\",\"bc!\",\"$&\",\"$&!\"]];\nlet count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,\"g\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"bc\",\"c\",0,thisValue]);\ncount+=1;}\nconst samplesSticky=[[\"b(c)\",\"bc!\",\"$$\",\"$!\"]];\ncount=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){\nconst searchValue=new RE(reStr,\"gy\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"bc\",\"c\",0,thisValue]);\ncount+=1;}"

theorem wrong_late : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const t=(function(){return this;})();let calls;
function getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}
const samples=[["b(c)","bc!","$&","$&!"]];
let count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,"g"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"bc","c",0,thisValue]);
count+=1;}
const samplesSticky=[["b(c)","bc!","$$","$!"]];
count=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){
const searchValue=new RE(reStr,"gy"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"bc","c",0,thisValue]);
count+=1;}"# = some false :=
  phased _ _ wrong_lateInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

private def wrong_countInput : Lex.Tokens × Program := callbackControlWrong% "let called=0;\nclass RE extends RegExp {\n [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }\n toString(){throw 'bad conversion';}\n}\nconst t=(function(){return this;})();let calls;\nfunction getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}\nconst samples=[[\"(v)\",\"xv\",\"$1\",\"x$1\"]];\nlet count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){\nconst searchValue=new RE(reStr,\"g\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;\nassert.sameValue(called,0,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,1,`calls.length -- ${message}`);\nassert.compareArray(calls[0],[t,\"v\",\"v\",1,thisValue]);\ncount+=1;}\nconst samplesSticky=[[\"(v)\",\"xv\",\"$1\",\"xv\"]];\ncount=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){\nconst searchValue=new RE(reStr,\"gy\"); const replaceFn=getFn(replaceValue);\nconst obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);\nconst message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;\nassert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);\nassert.sameValue(calls.length,0,`calls.length -- ${message}`);\ncount+=1;}"

theorem wrong_count : checked r#"let called=0;
class RE extends RegExp {
 [Symbol.replace](...args){ const actual=super[Symbol.replace](...args); called+=1; return actual; }
 toString(){throw 'bad conversion';}
}
const t=(function(){return this;})();let calls;
function getFn(val){return function replaceValueFn(...args){calls.push([this,...args]);return val;};}
const samples=[["(v)","xv","$1","x$1"]];
let count=0;for(const [reStr,thisValue,replaceValue,expected] of samples){
const searchValue=new RE(reStr,"g"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/g, () => '${replaceValue}')`;
assert.sameValue(called,0,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,1,`calls.length -- ${message}`);
assert.compareArray(calls[0],[t,"v","v",1,thisValue]);
count+=1;}
const samplesSticky=[["(v)","xv","$1","xv"]];
count=0;for(const [reStr,thisValue,replaceValue,expected] of samplesSticky){
const searchValue=new RE(reStr,"gy"); const replaceFn=getFn(replaceValue);
const obj=new String(thisValue); called=0; calls=[]; const actual=obj.replaceAll(searchValue,replaceFn);
const message=`sample ${count}: '${thisValue}'.replaceAll(/${reStr}/gy, () => '${replaceValue}')`;
assert.sameValue(called,1,`called -- ${message}`);assert.sameValue(actual,expected,`actual -- ${message}`);
assert.sameValue(calls.length,0,`calls.length -- ${message}`);
count+=1;}"# = some false :=
  phased _ _ wrong_countInput (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

end JsProof.Test262.RegExpSubclassCallback.Controls

#print axioms JsProof.Test262.RegExpSubclassCallback.Controls.wrong_template
#print axioms JsProof.Test262.RegExpSubclassCallback.Controls.wrong_position
#print axioms JsProof.Test262.RegExpSubclassCallback.Controls.wrong_capture
#print axioms JsProof.Test262.RegExpSubclassCallback.Controls.wrong_late
#print axioms JsProof.Test262.RegExpSubclassCallback.Controls.wrong_count
