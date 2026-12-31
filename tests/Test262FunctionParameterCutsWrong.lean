import Test262FunctionParameterCuts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionParameterCuts.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionParameterCuts.lexAll s | none
  let c ← FunctionParameterCuts.parse ts
  return FunctionParameterCuts.check c

theorem bad_class_1 : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(TypeError,()=>new Function(...test));}"# = some false := by kernel_rfl
theorem bad_class_2 : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["// line",") {"]];
for(const test of tests){DumpFunction(...test);assert.throws(TypeError,()=>new Function(...test));}"# = some false := by kernel_rfl
theorem bad_class_3 : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["q=`","` ){"]];
for(const test of tests){DumpFunction(...test);assert.throws(TypeError,()=>new Function(...test));}"# = some false := by kernel_rfl
theorem bad_class_4 : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[[") { var b=function(","};"],["z=function(","}) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(TypeError,()=>new Function(...test));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionParameterCuts.Wrong.bad_class_1
#print axioms JsProof.Test262.FunctionParameterCuts.Wrong.bad_class_2
#print axioms JsProof.Test262.FunctionParameterCuts.Wrong.bad_class_3
#print axioms JsProof.Test262.FunctionParameterCuts.Wrong.bad_class_4

end JsProof.Test262.FunctionParameterCuts.Wrong
