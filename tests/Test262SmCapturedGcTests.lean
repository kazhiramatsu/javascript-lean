import Test262SmCapturedGc
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmCapturedGc.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def invalid : Collector := fun _ h => {h with x := 0}
def live : Memory := ⟨4,5,some 4,GeneratorMeta.intrinsicHeap⟩
example : ¬ Keeps invalid := by
  intro ok
  have no := (ok 0 live rfl).2.2
  cases no
example : (query invalid 3 0 live).map Prod.fst = some [0,0,0] := by kernel_rfl
example : (query discard 3 0 live).map Prod.fst = some [5,6,7] := by kernel_rfl
example : (invokeFoo (seed 3 GeneratorMeta.intrinsicHeap)).isSome = false := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = some true := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<0;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),0);$262.gc();assert.sameValue(foo(),1);$262.gc();assert.sameValue(foo(),2);" = some true := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<3;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = some false := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),3);" = some false := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;} for(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x\n++;}\nfor(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<2;++i)yield\nx++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<513;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f2(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl
example : inspect "var foo;function *gen(){var x=0;foo=function(){return x++;}\nfor(var i=0;i<2;++i)yield x++;}var j=0;for(var i of gen())assert.sameValue(i,j++);function f1(x){var a,b,c,d,e,f,g;return x<=0?0:f1(x-1);}f1(7);function f2(x){var a=x,b=x;return x<=0?0:f1(x-1);}f2(0);$262.gc();assert.sameValue(foo(),2);$262.gc();assert.sameValue(foo(),3);$262.gc();assert.sameValue(foo(),4);" = none := by kernel_rfl

end JsProof.Test262.SmCapturedGc.Tests

#print axioms JsProof.Test262.SmCapturedGc.Memory
#print axioms JsProof.Test262.SmCapturedGc.publish
#print axioms JsProof.Test262.SmCapturedGc.increment
#print axioms JsProof.Test262.SmCapturedGc.make
#print axioms JsProof.Test262.SmCapturedGc.Op
#print axioms JsProof.Test262.SmCapturedGc.host
#print axioms JsProof.Test262.SmCapturedGc.resume
#print axioms JsProof.Test262.SmCapturedGc.body
#print axioms JsProof.Test262.SmCapturedGc.State
#print axioms JsProof.Test262.SmCapturedGc.begin
#print axioms JsProof.Test262.SmCapturedGc.after
#print axioms JsProof.Test262.SmCapturedGc.resultId
#print axioms JsProof.Test262.SmCapturedGc.finish
#print axioms JsProof.Test262.SmCapturedGc.Next
#print axioms JsProof.Test262.SmCapturedGc.next_iff
#print axioms JsProof.Test262.SmCapturedGc.caught_up
#print axioms JsProof.Test262.SmCapturedGc.ready
#print axioms JsProof.Test262.SmCapturedGc.captures
#print axioms JsProof.Test262.SmCapturedGc.last
#print axioms JsProof.Test262.SmCapturedGc.advance
#print axioms JsProof.Test262.SmCapturedGc.old_result
#print axioms JsProof.Test262.SmCapturedGc.exhausted_result
#print axioms JsProof.Test262.SmCapturedGc.stopped
#print axioms JsProof.Test262.SmCapturedGc.Drain
#print axioms JsProof.Test262.SmCapturedGc.Drain.unique
#print axioms JsProof.Test262.SmCapturedGc.collected
#print axioms JsProof.Test262.SmCapturedGc.drain
#print axioms JsProof.Test262.SmCapturedGc.completed
#print axioms JsProof.Test262.SmCapturedGc.exact_index
#print axioms JsProof.Test262.SmCapturedGc.FunctionKind
#print axioms JsProof.Test262.SmCapturedGc.Activation
#print axioms JsProof.Test262.SmCapturedGc.frame
#print axioms JsProof.Test262.SmCapturedGc.Recurses
#print axioms JsProof.Test262.SmCapturedGc.recurses
#print axioms JsProof.Test262.SmCapturedGc.Recurses.intact
#print axioms JsProof.Test262.SmCapturedGc.Collector
#print axioms JsProof.Test262.SmCapturedGc.Keeps
#print axioms JsProof.Test262.SmCapturedGc.retain
#print axioms JsProof.Test262.SmCapturedGc.retain_keeps
#print axioms JsProof.Test262.SmCapturedGc.discard
#print axioms JsProof.Test262.SmCapturedGc.discard_keeps
#print axioms JsProof.Test262.SmCapturedGc.invokeFoo
#print axioms JsProof.Test262.SmCapturedGc.invoke_live
#print axioms JsProof.Test262.SmCapturedGc.survives
#print axioms JsProof.Test262.SmCapturedGc.query
#print axioms JsProof.Test262.SmCapturedGc.values
#print axioms JsProof.Test262.SmCapturedGc.observable
#print axioms JsProof.Test262.SmCapturedGc.piece
#print axioms JsProof.Test262.SmCapturedGc.lex
#print axioms JsProof.Test262.SmCapturedGc.scanned
#print axioms JsProof.Test262.SmCapturedGc.Program
#print axioms JsProof.Test262.SmCapturedGc.natural
#print axioms JsProof.Test262.SmCapturedGc.post
#print axioms JsProof.Test262.SmCapturedGc.recursive
#print axioms JsProof.Test262.SmCapturedGc.probe
#print axioms JsProof.Test262.SmCapturedGc.parse
#print axioms JsProof.Test262.SmCapturedGc.seed
#print axioms JsProof.Test262.SmCapturedGc.Output
#print axioms JsProof.Test262.SmCapturedGc.Observed
#print axioms JsProof.Test262.SmCapturedGc.values_iff
#print axioms JsProof.Test262.SmCapturedGc.Bounded
#print axioms JsProof.Test262.SmCapturedGc.Runs
#print axioms JsProof.Test262.SmCapturedGc.approved
#print axioms JsProof.Test262.SmCapturedGc.approved_iff
#print axioms JsProof.Test262.SmCapturedGc.counters_exact
#print axioms JsProof.Test262.SmCapturedGc.Pass
#print axioms JsProof.Test262.SmCapturedGc.verified
#print axioms JsProof.Test262.SmCapturedGc.Pass.replay
