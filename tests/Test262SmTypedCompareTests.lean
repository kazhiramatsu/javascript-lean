import Test262SmTypedCompare
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedCompare.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : gate (some .cls) = none := by kernel_rfl
example : gate (some .object) = some (.fail .comparator) := by kernel_rfl
example : gate (some .proxy) = none := by kernel_rfl
example : ¬ JsProof.Objects.TypedArrays.Order.Allowed [] [(GeneratorMeta.num 0,GeneratorMeta.num 0)] := fun h => nomatch (h _ (.head _)).1

example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [[],{}]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [class {},()=>{},new Proxy(function(){},{}),Math.max]){typedArray.sort(validComparator);}typedArray.sort();" = some true := by kernel_rfl
example : inspect "const typedArray=new Int32Array(1);for(let invalidComparator of [0]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [undefined]){typedArray.sort(validComparator);}typedArray.sort();" = some false := by kernel_rfl
example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [Math.max]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [undefined]){typedArray.sort(validComparator);}typedArray.sort();" = some false := by kernel_rfl
example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [true]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [null]){typedArray.sort(validComparator);}typedArray.sort();" = some false := by kernel_rfl
example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [true]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [Math.min]){typedArray.sort(validComparator);}typedArray.sort();" = none := by kernel_rfl
example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [null]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [()\n=>{}]){typedArray.sort(validComparator);}typedArray.sort();" = none := by kernel_rfl
example : inspect "const typedArray=new Int32Array(0);for(let invalidComparator of [true]){assert.throws(TypeError,()=>typedArray.sort(invalidComparator));}for(let validComparator of [new Proxy({}, {})]){typedArray.sort(validComparator);}typedArray.sort();" = none := by kernel_rfl

end JsProof.Test262.SmTypedCompare.Tests

#print axioms JsProof.Test262.SmTypedCompare.Expr
#print axioms JsProof.Test262.SmTypedCompare.l
#print axioms JsProof.Test262.SmTypedCompare.cap
#print axioms JsProof.Test262.SmTypedCompare.env
#print axioms JsProof.Test262.SmTypedCompare.Expr.value
#print axioms JsProof.Test262.SmTypedCompare.Expr.callable
#print axioms JsProof.Test262.SmTypedCompare.Expr.accepts
#print axioms JsProof.Test262.SmTypedCompare.cloak
#print axioms JsProof.Test262.SmTypedCompare.hidden
#print axioms JsProof.Test262.SmTypedCompare.proxy_created
#print axioms JsProof.Test262.SmTypedCompare.capability
#print axioms JsProof.Test262.SmTypedCompare.class_callable
#print axioms JsProof.Test262.SmTypedCompare.unreachable
#print axioms JsProof.Test262.SmTypedCompare.no_comparisons
#print axioms JsProof.Test262.SmTypedCompare.accepts
#print axioms JsProof.Test262.SmTypedCompare.args
#print axioms JsProof.Test262.SmTypedCompare.allowed_iff
#print axioms JsProof.Test262.SmTypedCompare.gate
#print axioms JsProof.Test262.SmTypedCompare.dispatch
#print axioms JsProof.Test262.SmTypedCompare.method
#print axioms JsProof.Test262.SmTypedCompare.reached
#print axioms JsProof.Test262.SmTypedCompare.rejected
#print axioms JsProof.Test262.SmTypedCompare.lex
#print axioms JsProof.Test262.SmTypedCompare.scheme
#print axioms JsProof.Test262.SmTypedCompare.piece
#print axioms JsProof.Test262.SmTypedCompare.Program
#print axioms JsProof.Test262.SmTypedCompare.expr
#print axioms JsProof.Test262.SmTypedCompare.entries
#print axioms JsProof.Test262.SmTypedCompare.loop
#print axioms JsProof.Test262.SmTypedCompare.parse
#print axioms JsProof.Test262.SmTypedCompare.lookup
#print axioms JsProof.Test262.SmTypedCompare.inherited
#print axioms JsProof.Test262.SmTypedCompare.sort
#print axioms JsProof.Test262.SmTypedCompare.Complete
#print axioms JsProof.Test262.SmTypedCompare.result
#print axioms JsProof.Test262.SmTypedCompare.completed
#print axioms JsProof.Test262.SmTypedCompare.exact_result
#print axioms JsProof.Test262.SmTypedCompare.complete_iff
#print axioms JsProof.Test262.SmTypedCompare.Step
#print axioms JsProof.Test262.SmTypedCompare.permitted
#print axioms JsProof.Test262.SmTypedCompare.iterations
#print axioms JsProof.Test262.SmTypedCompare.usable
#print axioms JsProof.Test262.SmTypedCompare.Loop
#print axioms JsProof.Test262.SmTypedCompare.usable_iff
#print axioms JsProof.Test262.SmTypedCompare.fresh
#print axioms JsProof.Test262.SmTypedCompare.same
#print axioms JsProof.Test262.SmTypedCompare.approved
#print axioms JsProof.Test262.SmTypedCompare.Runs
#print axioms JsProof.Test262.SmTypedCompare.approved_iff
#print axioms JsProof.Test262.SmTypedCompare.Pass
#print axioms JsProof.Test262.SmTypedCompare.verified
#print axioms JsProof.Test262.SmTypedCompare.Pass.replay
