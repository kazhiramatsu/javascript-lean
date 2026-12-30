import Test262HarnessDeep
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessDeep.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : scalar (.primitive (.number .nan)) (.primitive (.number .nan)) = true := by kernel_rfl
example : scalar (.primitive (.number .negZero)) (.primitive (.number .posZero)) = true := by kernel_rfl
example : memo 2 1 [(1,2,false),(1,2,true)] = some false := by kernel_rfl
example : inspect "var a={x:2};var b={x:2};a.a=b;b.a=a;a.b=a;b.b=b;assert.deepEqual(b,a);" = some true := by kernel_rfl
example : inspect "assert.deepEqual({a:1,b:[true]},{b:[true],a:1});assert.throws(Test262Error,function(){assert.deepEqual({a:[true]},{a:[false]});});" = some true := by kernel_rfl
example : inspect "assert.deepEqual(new Map([[1,false],[1,true]]),new Map([[1,true]]));assert.throws(Test262Error,function(){assert.deepEqual(new Map([[1,2]]),new Set([[1,2]]));});" = some true := by kernel_rfl
example : inspect "var s1=Symbol();var s2=Symbol();assert.deepEqual(Object(s2),s2);assert.throws(Test262Error,function(){assert.deepEqual(s2,s1);});" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){assert.deepEqual(2n,2);});assert.deepEqual(Object(2n),2n);" = some true := by kernel_rfl
example : inspect "assert.deepEqual(new Set([1,1,2]),new Set([1,2]));assert.throws(Test262Error,function(){assert.deepEqual(new Set([1,2]),new Set([2,1]));});" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){assert.deepEqual(new Map([[1,true],[2,true]]),new Map([[2,true],[1,true]]));});" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){assert.deepEqual(null,undefined);});" = some true := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){assert.deepEqual([\"a\"],[]);});" = some true := by kernel_rfl
example : inspect "assert.deepEqual(Object('abc'),\"abc\");" = some true := by kernel_rfl
example : inspect "var a={x:2};var b={x:1};a.a=b;b.a=a;a.b=a;b.b=b;assert.deepEqual(b,a);" = some false := by kernel_rfl
example : inspect "var s1=Symbol();var s2=Symbol();assert.deepEqual(Object(s1),s2);assert.throws(Test262Error,function(){assert.deepEqual(s2,s1);});" = some false := by kernel_rfl
example : inspect "assert.deepEqual(new Map(),new Set());" = some false := by kernel_rfl
example : inspect "assert.throws(Test262Error,function(){assert.deepEqual(1,1);});" = some false := by kernel_rfl
example : inspect "assert.deepEqual(2n,2);" = some false := by kernel_rfl
example : inspect "assert.deepEqual(1n0,1n);" = none := by kernel_rfl
example : inspect "assert.deepEqual(01n,1n);" = none := by kernel_rfl
example : inspect "assert.deepEqual([],[]);;x" = none := by kernel_rfl
example : inspect "var a={};" = some false := by kernel_rfl
example : inspect "var Object=Symbol();assert.deepEqual(Object,Object);" = none := by kernel_rfl
example : inspect "assert.deepEqual(b,b);" = some false := by kernel_rfl
example : inspect "assert.deepEqual({get a(){}},{});" = none := by kernel_rfl

end JsProof.Test262.HarnessDeep.Tests

#print axioms JsProof.Test262.HarnessDeep.gate
#print axioms JsProof.Test262.HarnessDeep.Expr
#print axioms JsProof.Test262.HarnessDeep.Statement
#print axioms JsProof.Test262.HarnessDeep.Program
#print axioms JsProof.Test262.HarnessDeep.Slot
#print axioms JsProof.Test262.HarnessDeep.Store
#print axioms JsProof.Test262.HarnessDeep.tag
#print axioms JsProof.Test262.HarnessDeep.initial
#print axioms JsProof.Test262.HarnessDeep.slot
#print axioms JsProof.Test262.HarnessDeep.alloc
#print axioms JsProof.Test262.HarnessDeep.allocated
#print axioms JsProof.Test262.HarnessDeep.read
#print axioms JsProof.Test262.HarnessDeep.read_ok
#print axioms JsProof.Test262.HarnessDeep.link
#print axioms JsProof.Test262.HarnessDeep.linked
#print axioms JsProof.Test262.HarnessDeep.entries
#print axioms JsProof.Test262.HarnessDeep.elements
#print axioms JsProof.Test262.HarnessDeep.position
#print axioms JsProof.Test262.HarnessDeep.indexed
#print axioms JsProof.Test262.HarnessDeep.createArray
#print axioms JsProof.Test262.HarnessDeep.created_array
#print axioms JsProof.Test262.HarnessDeep.install
#print axioms JsProof.Test262.HarnessDeep.entry
#print axioms JsProof.Test262.HarnessDeep.insertAll
#print axioms JsProof.Test262.HarnessDeep.Inserts
#print axioms JsProof.Test262.HarnessDeep.inserted
#print axioms JsProof.Test262.HarnessDeep.input
#print axioms JsProof.Test262.HarnessDeep.keyed
#print axioms JsProof.Test262.HarnessDeep.keyed_visits
#print axioms JsProof.Test262.HarnessDeep.boxed
#print axioms JsProof.Test262.HarnessDeep.Evaluator
#print axioms JsProof.Test262.HarnessDeep.arguments
#print axioms JsProof.Test262.HarnessDeep.eval
#print axioms JsProof.Test262.HarnessDeep.fresh_symbols
#print axioms JsProof.Test262.HarnessDeep.units
#print axioms JsProof.Test262.HarnessDeep.units_exact
#print axioms JsProof.Test262.HarnessDeep.names
#print axioms JsProof.Test262.HarnessDeep.enumerated
#print axioms JsProof.Test262.HarnessDeep.place
#print axioms JsProof.Test262.HarnessDeep.sort
#print axioms JsProof.Test262.HarnessDeep.placed
#print axioms JsProof.Test262.HarnessDeep.permuted
#print axioms JsProof.Test262.HarnessDeep.Increasing
#print axioms JsProof.Test262.HarnessDeep.place_order
#print axioms JsProof.Test262.HarnessDeep.sorted
#print axioms JsProof.Test262.HarnessDeep.View
#print axioms JsProof.Test262.HarnessDeep.view
#print axioms JsProof.Test262.HarnessDeep.unboxed
#print axioms JsProof.Test262.HarnessDeep.scalar
#print axioms JsProof.Test262.HarnessDeep.scalar_iff
#print axioms JsProof.Test262.HarnessDeep.symbol_iff
#print axioms JsProof.Test262.HarnessDeep.Pair
#print axioms JsProof.Test262.HarnessDeep.zip
#print axioms JsProof.Test262.HarnessDeep.entriesTogether
#print axioms JsProof.Test262.HarnessDeep.properties
#print axioms JsProof.Test262.HarnessDeep.structural
#print axioms JsProof.Test262.HarnessDeep.iterator
#print axioms JsProof.Test262.HarnessDeep.visited
#print axioms JsProof.Test262.HarnessDeep.byKind
#print axioms JsProof.Test262.HarnessDeep.opening
#print axioms JsProof.Test262.HarnessDeep.different_tag
#print axioms JsProof.Test262.HarnessDeep.Cache
#print axioms JsProof.Test262.HarnessDeep.memo
#print axioms JsProof.Test262.HarnessDeep.reversed
#print axioms JsProof.Test262.HarnessDeep.remember
#print axioms JsProof.Test262.HarnessDeep.Plan
#print axioms JsProof.Test262.HarnessDeep.classify
#print axioms JsProof.Test262.HarnessDeep.plan
#print axioms JsProof.Test262.HarnessDeep.repeated
#print axioms JsProof.Test262.HarnessDeep.Reply
#print axioms JsProof.Test262.HarnessDeep.Compare
#print axioms JsProof.Test262.HarnessDeep.sequence
#print axioms JsProof.Test262.HarnessDeep.compare
#print axioms JsProof.Test262.HarnessDeep.Compared
#print axioms JsProof.Test262.HarnessDeep.compared_iff
#print axioms JsProof.Test262.HarnessDeep.ComparedAll
#print axioms JsProof.Test262.HarnessDeep.compared_all
#print axioms JsProof.Test262.HarnessDeep.cycle
#print axioms JsProof.Test262.HarnessDeep.simple
#print axioms JsProof.Test262.HarnessDeep.Seen
#print axioms JsProof.Test262.HarnessDeep.Printed
#print axioms JsProof.Test262.HarnessDeep.Formatter
#print axioms JsProof.Test262.HarnessDeep.mark
#print axioms JsProof.Test262.HarnessDeep.Piece
#print axioms JsProof.Test262.HarnessDeep.piece
#print axioms JsProof.Test262.HarnessDeep.joinPieces
#print axioms JsProof.Test262.HarnessDeep.fieldPieces
#print axioms JsProof.Test262.HarnessDeep.renderObject
#print axioms JsProof.Test262.HarnessDeep.format
#print axioms JsProof.Test262.HarnessDeep.failure
#print axioms JsProof.Test262.HarnessDeep.diagnostic
#print axioms JsProof.Test262.HarnessDeep.check
#print axioms JsProof.Test262.HarnessDeep.Observed
#print axioms JsProof.Test262.HarnessDeep.observed
#print axioms JsProof.Test262.HarnessDeep.step
#print axioms JsProof.Test262.HarnessDeep.runAll
#print axioms JsProof.Test262.HarnessDeep.Trace
#print axioms JsProof.Test262.HarnessDeep.traced
#print axioms JsProof.Test262.HarnessDeep.tests
#print axioms JsProof.Test262.HarnessDeep.run
#print axioms JsProof.Test262.HarnessDeep.Execution
#print axioms JsProof.Test262.HarnessDeep.executed
#print axioms JsProof.Test262.HarnessDeep.Runs
#print axioms JsProof.Test262.HarnessDeep.approved
#print axioms JsProof.Test262.HarnessDeep.complete
#print axioms JsProof.Test262.HarnessDeep.approved_iff
#print axioms JsProof.Test262.HarnessDeep.scan
#print axioms JsProof.Test262.HarnessDeep.lex
#print axioms JsProof.Test262.HarnessDeep.Decode.Read
#print axioms JsProof.Test262.HarnessDeep.Decode.variableName
#print axioms JsProof.Test262.HarnessDeep.Decode.keyName
#print axioms JsProof.Test262.HarnessDeep.Decode.items
#print axioms JsProof.Test262.HarnessDeep.Decode.fields
#print axioms JsProof.Test262.HarnessDeep.Decode.expr
#print axioms JsProof.Test262.HarnessDeep.Decode.assertion
#print axioms JsProof.Test262.HarnessDeep.Decode.statement
#print axioms JsProof.Test262.HarnessDeep.Decode.program
#print axioms JsProof.Test262.HarnessDeep.parse
#print axioms JsProof.Test262.HarnessDeep.Pass
#print axioms JsProof.Test262.HarnessDeep.verified
#print axioms JsProof.Test262.HarnessDeep.Pass.replay
