import Test262FunctionParameterCuts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionParameterCuts.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionParameterCuts.lexAll s | none
  let c ← FunctionParameterCuts.parse ts
  return FunctionParameterCuts.check c

theorem block_open : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl
theorem line_skip : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["// line",") {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl
theorem tick_open : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["q=`","` ){"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl
theorem extra_rp : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[[") { var b=function(","};"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl
theorem partial_default : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["z=function(","}) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl
theorem mixed_batch : checked r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["// line",") {"],["z=function(","}) {"],["q=`","` ){"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.block_open
#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.line_skip
#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.tick_open
#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.extra_rp
#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.partial_default
#print axioms JsProof.Test262.FunctionParameterCuts.Ordinary.mixed_batch

end JsProof.Test262.FunctionParameterCuts.Ordinary
