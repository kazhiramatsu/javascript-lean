import Test262ErmAdopt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmAdopt.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = some true := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestSkip(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = some false := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestBad2(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = some false := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,4,5]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = some false := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return\nv});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = none := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(ReferenceError,()=>TestBad(),\"probe\");" = none := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestBad(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = none := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()\n=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = none := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(4)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4]);" = none := by kernel_rfl
example : inspect "function TestSkip(){let stack=new DisposableStack();stack.dispose();stack.adopt(4,function(v){return v});};assert.throws(ReferenceError,()=>TestOut(),\"probe\");function TestBad(){let stack=new DisposableStack();stack.adopt(4,5);};assert.throws(TypeError,()=>TestBad(),\"probe\");let valuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.adopt(4,function(v){valuesNormal.push(v)});const disposable={value:1,[Symbol.dispose](){valuesNormal.push(5);}};stack.use(disposable);stack.adopt(8,function(v){valuesNormal.push(v)});stack.dispose();})();assert.compareArray(valuesNormal,[8,5,4]);function TestLate(){let stack=new DisposableStack();stack.dispose();stack.defer(()=>console.log(4));};assert.throws(ReferenceError,()=>TestLate(),\"probe\");function TestBad2(){let stack=new DisposableStack();stack.defer(4);};assert.throws(TypeError,()=>TestBad2(),\"probe\");let deferValuesNormal=[];(function TestFOO(){let stack=new DisposableStack();stack.defer(()=>deferValuesNormal.push(4));const disposable={value:1,[Symbol.dispose](){deferValuesNormal.push(5);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(8));stack.dispose();})();assert.compareArray(deferValuesNormal,[8,5,4])" = none := by kernel_rfl

end JsProof.Test262.ErmAdopt.Tests

#print axioms JsProof.Test262.ErmAdopt.lex
#print axioms JsProof.Test262.ErmAdopt.unresolved
#print axioms JsProof.Test262.ErmAdopt.locate
#print axioms JsProof.Test262.ErmAdopt.read
#print axioms JsProof.Test262.ErmAdopt.evaluate
#print axioms JsProof.Test262.ErmAdopt.Unresolved
#print axioms JsProof.Test262.ErmAdopt.early
#print axioms JsProof.Test262.ErmAdopt.Reason
#print axioms JsProof.Test262.ErmAdopt.Reason.tag
#print axioms JsProof.Test262.ErmAdopt.Reason.ctor
#print axioms JsProof.Test262.ErmAdopt.Reason.ex
#print axioms JsProof.Test262.ErmAdopt.Attempt
#print axioms JsProof.Test262.ErmAdopt.Attempt.commands
#print axioms JsProof.Test262.ErmAdopt.Reason.slot
#print axioms JsProof.Test262.ErmAdopt.reject
#print axioms JsProof.Test262.ErmAdopt.Denied
#print axioms JsProof.Test262.ErmAdopt.denied
#print axioms JsProof.Test262.ErmAdopt.closed_no_call
#print axioms JsProof.Test262.ErmAdopt.invalid
#print axioms JsProof.Test262.ErmAdopt.late
#print axioms JsProof.Test262.ErmAdopt.Batch
#print axioms JsProof.Test262.ErmAdopt.Program
#print axioms JsProof.Test262.ErmAdopt.Program.names
#print axioms JsProof.Test262.ErmAdopt.unique
#print axioms JsProof.Test262.ErmAdopt.drop_length
#print axioms JsProof.Test262.ErmAdopt.Batch.ops
#print axioms JsProof.Test262.ErmAdopt.scope
#print axioms JsProof.Test262.ErmAdopt.Scoped
#print axioms JsProof.Test262.ErmAdopt.scoped_call
#print axioms JsProof.Test262.ErmAdopt.run
#print axioms JsProof.Test262.ErmAdopt.Execution
#print axioms JsProof.Test262.ErmAdopt.executed
#print axioms JsProof.Test262.ErmAdopt.inert_argument
#print axioms JsProof.Test262.ErmAdopt.Runs
#print axioms JsProof.Test262.ErmAdopt.approved
#print axioms JsProof.Test262.ErmAdopt.approved_iff
#print axioms JsProof.Test262.ErmAdopt.Decode.declaration
#print axioms JsProof.Test262.ErmAdopt.Decode.call
#print axioms JsProof.Test262.ErmAdopt.Decode.arrow
#print axioms JsProof.Test262.ErmAdopt.Decode.missing
#print axioms JsProof.Test262.ErmAdopt.Decode.assertion
#print axioms JsProof.Test262.ErmAdopt.Decode.wrongAdopt
#print axioms JsProof.Test262.ErmAdopt.Decode.tooLate
#print axioms JsProof.Test262.ErmAdopt.Decode.wrongDefer
#print axioms JsProof.Test262.ErmAdopt.Decode.callback
#print axioms JsProof.Test262.ErmAdopt.Decode.batch
#print axioms JsProof.Test262.ErmAdopt.Decode.program
#print axioms JsProof.Test262.ErmAdopt.parse
#print axioms JsProof.Test262.ErmAdopt.Pass
#print axioms JsProof.Test262.ErmAdopt.verified
#print axioms JsProof.Test262.ErmAdopt.Pass.replay
