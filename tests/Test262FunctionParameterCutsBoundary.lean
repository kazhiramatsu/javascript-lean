import Test262FunctionParameterCuts
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionParameterCuts.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionParameterCuts.lexAll s | return false
  return (FunctionParameterCuts.parse ts).isSome

theorem excluded_no_end : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*foo","body"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_accepted : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["",""]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_advanced : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["a?",""]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["z='","'"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_guard : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["var x","a"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_overflow : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"],["// line",") {"],["q=`","` ){"],[") { var b=function(","};"],["z=function(","}) {"],["/*open","close*/) {"],["// line",") {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_plus : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length+1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}0;"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()
=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_no_eval : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";;}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_spread : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*open","close*/) {"]];
for(const test of tests){DumpFunction(test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_injected : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["/*","*/){};throw 0;{"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl
theorem excluded_tagged : admitted r#"function DumpFunction(...args){let code="function anonymous(";code+=args.slice(0,-1).join(", ");code+=") {\n";code+=args[args.length-1];code+="\n}";eval(code);}
const tests=[["a=`","${1}`) {"]];
for(const test of tests){DumpFunction(...test);assert.throws(SyntaxError,()=>new Function(...test));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_no_end
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_accepted
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_advanced
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_escape
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_guard
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_empty
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_overflow
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_plus
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_restricted
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_no_eval
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_spread
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_injected
#print axioms JsProof.Test262.FunctionParameterCuts.Boundary.excluded_tagged

end JsProof.Test262.FunctionParameterCuts.Boundary
