import Test262SmIterationGc
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmIterationGc.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def oneCase (s : String) : Option Nat := do
  let (r,[]) ← row (← (lex s).toOption) | none
  execute r
example : oneCase "TestGenerator(function* g92(){yield 10;return 11;}, [10,11], \"delta\", [10,11]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g95(){var x=yield 71; yield 5; return x}, [71,5,undefined], \"OK\", [71,5,\"OK\"]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g96(){yield 'a';$262.gc();yield 'b'}, ['a','b',undefined], \"Q\", ['a','b',undefined]);" = some 9 := by kernel_rfl
example : oneCase "TestGenerator(function g60(){return (function*(a,b,c,d) {arguments[0]='alpha';arguments[1]=21;arguments[2]=22;arguments[3]=23;yield a;yield b;yield c;yield d})(\"Aa\",\"Bb\")}, [\"alpha\",21,undefined,undefined,undefined], \"p\", [\"alpha\",21,undefined,undefined,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function g61(){return (function*(a,b,c,d) {\"use strict\";arguments[0]='alpha';arguments[1]=21;arguments[2]=22;arguments[3]=23;yield a;yield b;yield c;yield d})(\"Aa\",\"Bb\")}, [\"Aa\",\"Bb\",undefined,undefined,undefined], \"p\", [\"Aa\",\"Bb\",undefined,undefined,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g98(){return (yield (7+(yield 8)+9))+(yield (1+(yield 0)+3));},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g98(){try {throw (yield (7+(yield 8)+9))} catch(e){if(typeof e=='object')throw e;return e+(yield (1+(yield 0)+3));}},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function(){return GeneratorFunction('x','y','yield x+y')(7,2)},[9,undefined],\"n\",[9,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function(){return ({x:38, g: function*(a){yield this.x}}).g(1);},[38,undefined],\"n\",[38,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function g91(){function* g(){yield this.x; yield this.y;}var o={start:g,x:7,y:9};return o.start()},[7,9,undefined],\"n\",[7,9,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function g65(){return (function(a,b,c,d){return (function*(){yield a;yield b;yield c;yield d})()})(\"Hello\")},[\"Hello\",undefined,undefined,undefined,undefined],\"n\",[\"Hello\",undefined,undefined,undefined,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function g67(){return (function*(a,b,c,d){for(var i=0;i<arguments.length;i++){yield arguments[i]}})(8,7,6,5,4)},[8,7,6,5,4,undefined],\"n\",[8,7,6,5,4,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g69(){var x=7;yield x;with({x:9}){yield x;}yield x},[7,9,7,undefined],\"n\",[7,9,7,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g71(){for(var x=0;x<2;x++){yield x;}},[0,1,undefined],\"n\",[0,1,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g77(){try{return (yield (7+(yield 8)+9))+(yield (1+(yield 0)+3));}catch(e){throw e;}},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g99(){yield (7+(yield 8)+9);yield (1+(yield 0)+3);},[8,NaN,0,NaN,undefined],\"Q\",[8,\"7Q9\",0,\"1Q3\",undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(new GeneratorFunction(\"yield 61\"),[61,undefined],\"n\",[61,undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g96(){},[undefined],\"p\",[undefined]);" = some 0 := by kernel_rfl
example : oneCase "TestGenerator(function* g95(){var x=yield 71; yield 5; return x}, [71,5,undefined], \"OK\", [71,5,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function g60(){return (function*(a,b,c,d) {arguments[0]='alpha';arguments[3]=21;arguments[2]=22;arguments[3]=23;yield a;yield b;yield c;yield d})(\"Aa\",\"Bb\")}, [\"alpha\",21,undefined,undefined,undefined], \"p\", [\"alpha\",21,undefined,undefined,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function g61(){return (function*(a,b,c,d) {\"use\\x20strict\";arguments[0]='alpha';arguments[1]=21;arguments[2]=22;arguments[3]=23;yield a;yield b;yield c;yield d})(\"Aa\",\"Bb\")}, [\"Aa\",\"Bb\",undefined,undefined,undefined], \"p\", [\"Aa\",\"Bb\",undefined,undefined,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function* g98(){try {throw (yield (7+(yield 8)+9))} catch(e){if(typeof e=='string')throw e;return e+(yield (1+(yield 0)+3));}},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function(){return GeneratorFunction('x','y','yield x-y')(7,2)},[9,undefined],\"n\",[9,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function(){return ({x:38, g: function*(a){yield this.y}}).g(1);},[38,undefined],\"n\",[38,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function* g71(){for(var x=0;x<2;x\n++){yield x;}},[0,1,undefined],\"n\",[0,1,undefined]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function* g77(){try{return (yield (7+(yield 8)+9))+(yield (1+(yield 0)+3));}catch(e){throw\ne;}},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = none := by kernel_rfl
example : oneCase "TestGenerator(function* g77(){try{return\n(yield (7+(yield 8)+9))+(yield (1+(yield 0)+3));}catch(e){throw e;}},[8,NaN,0,NaN,NaN],\"Q\",[8,\"7Q9\",0,\"1Q3\",\"QQ\"]);" = none := by kernel_rfl
example : oneCase "TestGenerator(new GeneratorFunction(\"yield 61\"),[61,61],\"n\",[61,undefined]);" = none := by kernel_rfl

def interruptedCase (which : Variant) (ctor : Nat) : Option Nat :=
  run which.body [⟨.next .undef,.result (GeneratorMeta.num 1) false⟩,
    ⟨.next .undef,.result (GeneratorMeta.num 2) false⟩,
    ⟨.raise 6,.result (GeneratorMeta.num 3) false⟩,⟨.raise 7,.throws ctor⟩,finalNext]

example : interruptedCase .cleanup 3 = some 0 := by kernel_rfl
example : interruptedCase .cleanup 1 = none := by kernel_rfl
example : interruptedCase .handler 3 = none := by kernel_rfl
example : run (caughtBody (GeneratorMeta.num 7)) [⟨.next .undef,.result (GeneratorMeta.num 7) false⟩,
    ⟨.raise 6,.result (.object 5) false⟩] = none := by kernel_rfl
example : run (caughtBody (GeneratorMeta.num 7)) [⟨.next .undef,.result (GeneratorMeta.num 7) false⟩,
    ⟨.raise 6,.result (.object 6) false⟩,finalNext] = some 0 := by kernel_rfl
example : run (caughtBody (GeneratorMeta.num 7)) [⟨.next .undef,.result (GeneratorMeta.num 7) false⟩] = none :=
  by kernel_rfl
example : (actions false 12 (((lex "assert.throws(Sentinel2,function(){iter.next();});}").toOption).getD [])).isSome =
    false := by kernel_rfl



end JsProof.Test262.SmIterationGc.Tests

#print axioms JsProof.Test262.SmIterationGc.Op
#print axioms JsProof.Test262.SmIterationGc.host
#print axioms JsProof.Test262.SmIterationGc.Body
#print axioms JsProof.Test262.SmIterationGc.Stage
#print axioms JsProof.Test262.SmIterationGc.State
#print axioms JsProof.Test262.SmIterationGc.Query
#print axioms JsProof.Test262.SmIterationGc.Query.message
#print axioms JsProof.Test262.SmIterationGc.Output
#print axioms JsProof.Test262.SmIterationGc.resume
#print axioms JsProof.Test262.SmIterationGc.finish
#print axioms JsProof.Test262.SmIterationGc.call
#print axioms JsProof.Test262.SmIterationGc.Step
#print axioms JsProof.Test262.SmIterationGc.step_iff
#print axioms JsProof.Test262.SmIterationGc.Step.unique
#print axioms JsProof.Test262.SmIterationGc.first_ignored
#print axioms JsProof.Test262.SmIterationGc.untouched
#print axioms JsProof.Test262.SmIterationGc.done_next
#print axioms JsProof.Test262.SmIterationGc.done_throw
#print axioms JsProof.Test262.SmIterationGc.collection_preserves
#print axioms JsProof.Test262.SmIterationGc.Fields
#print axioms JsProof.Test262.SmIterationGc.materialize
#print axioms JsProof.Test262.SmIterationGc.different
#print axioms JsProof.Test262.SmIterationGc.busy
#print axioms JsProof.Test262.SmIterationGc.reentry
#print axioms JsProof.Test262.SmIterationGc.record
#print axioms JsProof.Test262.SmIterationGc.answer
#print axioms JsProof.Test262.SmIterationGc.outcome
#print axioms JsProof.Test262.SmIterationGc.dispatch
#print axioms JsProof.Test262.SmIterationGc.Passed
#print axioms JsProof.Test262.SmIterationGc.started
#print axioms JsProof.Test262.SmIterationGc.forwarded
#print axioms JsProof.Test262.SmIterationGc.Bridge
#print axioms JsProof.Test262.SmIterationGc.bridge_iff
#print axioms JsProof.Test262.SmIterationGc.terminal_result
#print axioms JsProof.Test262.SmIterationGc.sentinel
#print axioms JsProof.Test262.SmIterationGc.heap
#print axioms JsProof.Test262.SmIterationGc.ctor
#print axioms JsProof.Test262.SmIterationGc.actual_ctor
#print axioms JsProof.Test262.SmIterationGc.Expect
#print axioms JsProof.Test262.SmIterationGc.matchesOutput
#print axioms JsProof.Test262.SmIterationGc.Matches
#print axioms JsProof.Test262.SmIterationGc.matching
#print axioms JsProof.Test262.SmIterationGc.Check
#print axioms JsProof.Test262.SmIterationGc.History
#print axioms JsProof.Test262.SmIterationGc.replay
#print axioms JsProof.Test262.SmIterationGc.Transfer
#print axioms JsProof.Test262.SmIterationGc.Played
#print axioms JsProof.Test262.SmIterationGc.transfer_iff
#print axioms JsProof.Test262.SmIterationGc.replay_iff
#print axioms JsProof.Test262.SmIterationGc.Played.both
#print axioms JsProof.Test262.SmIterationGc.Played.unique
#print axioms JsProof.Test262.SmIterationGc.initial
#print axioms JsProof.Test262.SmIterationGc.complete
#print axioms JsProof.Test262.SmIterationGc.run
#print axioms JsProof.Test262.SmIterationGc.Both
#print axioms JsProof.Test262.SmIterationGc.run_iff
#print axioms JsProof.Test262.SmIterationGc.finalNext
#print axioms JsProof.Test262.SmIterationGc.insertThrow
#print axioms JsProof.Test262.SmIterationGc.normal
#print axioms JsProof.Test262.SmIterationGc.faults
#print axioms JsProof.Test262.SmIterationGc.previous
#print axioms JsProof.Test262.SmIterationGc.each_fault
#print axioms JsProof.Test262.SmIterationGc.fault_count
#print axioms JsProof.Test262.SmIterationGc.Samples
#print axioms JsProof.Test262.SmIterationGc.Samples.plan
#print axioms JsProof.Test262.SmIterationGc.trial_count
#print axioms JsProof.Test262.SmIterationGc.repeatRuns
#print axioms JsProof.Test262.SmIterationGc.Series
#print axioms JsProof.Test262.SmIterationGc.series_iff
#print axioms JsProof.Test262.SmIterationGc.Series.each
#print axioms JsProof.Test262.SmIterationGc.all_positions
#print axioms JsProof.Test262.SmIterationGc.normal_both
#print axioms JsProof.Test262.SmIterationGc.copies
#print axioms JsProof.Test262.SmIterationGc.Series.ordinary
#print axioms JsProof.Test262.SmIterationGc.emit
#print axioms JsProof.Test262.SmIterationGc.sequence
#print axioms JsProof.Test262.SmIterationGc.invalid
#print axioms JsProof.Test262.SmIterationGc.halt
#print axioms JsProof.Test262.SmIterationGc.interrupted
#print axioms JsProof.Test262.SmIterationGc.collected
#print axioms JsProof.Test262.SmIterationGc.nan
#print axioms JsProof.Test262.SmIterationGc.text
#print axioms JsProof.Test262.SmIterationGc.Expression
#print axioms JsProof.Test262.SmIterationGc.surround
#print axioms JsProof.Test262.SmIterationGc.combine
#print axioms JsProof.Test262.SmIterationGc.operand
#print axioms JsProof.Test262.SmIterationGc.pair
#print axioms JsProof.Test262.SmIterationGc.finishSum
#print axioms JsProof.Test262.SmIterationGc.addBoth
#print axioms JsProof.Test262.SmIterationGc.rewound
#print axioms JsProof.Test262.SmIterationGc.handle
#print axioms JsProof.Test262.SmIterationGc.inCatch
#print axioms JsProof.Test262.SmIterationGc.rethrows
#print axioms JsProof.Test262.SmIterationGc.cleanup
#print axioms JsProof.Test262.SmIterationGc.cleanup_normal
#print axioms JsProof.Test262.SmIterationGc.cleanup_replaced
#print axioms JsProof.Test262.SmIterationGc.parameter
#print axioms JsProof.Test262.SmIterationGc.parameters
#print axioms JsProof.Test262.SmIterationGc.strict_args
#print axioms JsProof.Test262.SmIterationGc.mapped_args
#print axioms JsProof.Test262.SmIterationGc.absent_arg
#print axioms JsProof.Test262.SmIterationGc.index_reads
#print axioms JsProof.Test262.SmIterationGc.pairStore
#print axioms JsProof.Test262.SmIterationGc.field
#print axioms JsProof.Test262.SmIterationGc.field_read
#print axioms JsProof.Test262.SmIterationGc.member_receiver
#print axioms JsProof.Test262.SmIterationGc.Direct
#print axioms JsProof.Test262.SmIterationGc.Direct.build
#print axioms JsProof.Test262.SmIterationGc.Factory
#print axioms JsProof.Test262.SmIterationGc.Factory.values
#print axioms JsProof.Test262.SmIterationGc.Source
#print axioms JsProof.Test262.SmIterationGc.Source.generator
#print axioms JsProof.Test262.SmIterationGc.dynamic
#print axioms JsProof.Test262.SmIterationGc.split_dynamic
#print axioms JsProof.Test262.SmIterationGc.Source.compile
#print axioms JsProof.Test262.SmIterationGc.realm
#print axioms JsProof.Test262.SmIterationGc.identity
#print axioms JsProof.Test262.SmIterationGc.method_dispatch
#print axioms JsProof.Test262.SmIterationGc.Row
#print axioms JsProof.Test262.SmIterationGc.execute
#print axioms JsProof.Test262.SmIterationGc.Evaluated
#print axioms JsProof.Test262.SmIterationGc.evaluated_iff
#print axioms JsProof.Test262.SmIterationGc.eq
#print axioms JsProof.Test262.SmIterationGc.lt
#print axioms JsProof.Test262.SmIterationGc.piece
#print axioms JsProof.Test262.SmIterationGc.scheme
#print axioms JsProof.Test262.SmIterationGc.lex
#print axioms JsProof.Test262.SmIterationGc.scalar
#print axioms JsProof.Test262.SmIterationGc.values
#print axioms JsProof.Test262.SmIterationGc.stmt
#print axioms JsProof.Test262.SmIterationGc.afterWord
#print axioms JsProof.Test262.SmIterationGc.endCall
#print axioms JsProof.Test262.SmIterationGc.funName
#print axioms JsProof.Test262.SmIterationGc.oneOperand
#print axioms JsProof.Test262.SmIterationGc.plusOperand
#print axioms JsProof.Test262.SmIterationGc.innerOperand
#print axioms JsProof.Test262.SmIterationGc.addition
#print axioms JsProof.Test262.SmIterationGc.tryOperands
#print axioms JsProof.Test262.SmIterationGc.yieldValues
#print axioms JsProof.Test262.SmIterationGc.localVar
#print axioms JsProof.Test262.SmIterationGc.increment
#print axioms JsProof.Test262.SmIterationGc.direct
#print axioms JsProof.Test262.SmIterationGc.formalNames
#print axioms JsProof.Test262.SmIterationGc.yieldFormal
#print axioms JsProof.Test262.SmIterationGc.yieldAll
#print axioms JsProof.Test262.SmIterationGc.applied
#print axioms JsProof.Test262.SmIterationGc.update
#print axioms JsProof.Test262.SmIterationGc.literalCall
#print axioms JsProof.Test262.SmIterationGc.thisRead
#print axioms JsProof.Test262.SmIterationGc.member
#print axioms JsProof.Test262.SmIterationGc.fromString
#print axioms JsProof.Test262.SmIterationGc.ordinary
#print axioms JsProof.Test262.SmIterationGc.source
#print axioms JsProof.Test262.SmIterationGc.row
#print axioms JsProof.Test262.SmIterationGc.beginFn
#print axioms JsProof.Test262.SmIterationGc.fnCall
#print axioms JsProof.Test262.SmIterationGc.nextCheck
#print axioms JsProof.Test262.SmIterationGc.doneCheck
#print axioms JsProof.Test262.SmIterationGc.assignIter
#print axioms JsProof.Test262.SmIterationGc.iteratorStart
#print axioms JsProof.Test262.SmIterationGc.simpleYield
#print axioms JsProof.Test262.SmIterationGc.prelude
#print axioms JsProof.Test262.SmIterationGc.firstChecks
#print axioms JsProof.Test262.SmIterationGc.first_script
#print axioms JsProof.Test262.SmIterationGc.forStart
#print axioms JsProof.Test262.SmIterationGc.plain
#print axioms JsProof.Test262.SmIterationGc.supplied
#print axioms JsProof.Test262.SmIterationGc.forExpected
#print axioms JsProof.Test262.SmIterationGc.resultAt
#print axioms JsProof.Test262.SmIterationGc.loop
#print axioms JsProof.Test262.SmIterationGc.throwsStart
#print axioms JsProof.Test262.SmIterationGc.throwsEnd
#print axioms JsProof.Test262.SmIterationGc.throwLoop
#print axioms JsProof.Test262.SmIterationGc.forwardedCall
#print axioms JsProof.Test262.SmIterationGc.three
#print axioms JsProof.Test262.SmIterationGc.helper
#print axioms JsProof.Test262.SmIterationGc.proper_prefix
#print axioms JsProof.Test262.SmIterationGc.Variant
#print axioms JsProof.Test262.SmIterationGc.Variant.name
#print axioms JsProof.Test262.SmIterationGc.Variant.extra
#print axioms JsProof.Test262.SmIterationGc.caughtBody
#print axioms JsProof.Test262.SmIterationGc.Variant.body
#print axioms JsProof.Test262.SmIterationGc.saved
#print axioms JsProof.Test262.SmIterationGc.caughtSyntax
#print axioms JsProof.Test262.SmIterationGc.cleanupSyntax
#print axioms JsProof.Test262.SmIterationGc.Variant.syntaxBody
#print axioms JsProof.Test262.SmIterationGc.sentinelName
#print axioms JsProof.Test262.SmIterationGc.nextAction
#print axioms JsProof.Test262.SmIterationGc.actions
#print axioms JsProof.Test262.SmIterationGc.freshCalls
#print axioms JsProof.Test262.SmIterationGc.trials
#print axioms JsProof.Test262.SmIterationGc.instantiate
#print axioms JsProof.Test262.SmIterationGc.group
#print axioms JsProof.Test262.SmIterationGc.recurse
#print axioms JsProof.Test262.SmIterationGc.recursion
#print axioms JsProof.Test262.SmIterationGc.typeProto
#print axioms JsProof.Test262.SmIterationGc.issue
#print axioms JsProof.Test262.SmIterationGc.raised
#print axioms JsProof.Test262.SmIterationGc.Refused
#print axioms JsProof.Test262.SmIterationGc.refuses
#print axioms JsProof.Test262.SmIterationGc.ReentryAt
#print axioms JsProof.Test262.SmIterationGc.reentry_at
#print axioms JsProof.Test262.SmIterationGc.Reentered
#print axioms JsProof.Test262.SmIterationGc.reentered
#print axioms JsProof.Test262.SmIterationGc.rows
#print axioms JsProof.Test262.SmIterationGc.Program
#print axioms JsProof.Test262.SmIterationGc.parse
#print axioms JsProof.Test262.SmIterationGc.batch
#print axioms JsProof.Test262.SmIterationGc.Completed
#print axioms JsProof.Test262.SmIterationGc.batch_iff
#print axioms JsProof.Test262.SmIterationGc.Completed.each
#print axioms JsProof.Test262.SmIterationGc.Completed.append
#print axioms JsProof.Test262.SmIterationGc.approved
#print axioms JsProof.Test262.SmIterationGc.Runs
#print axioms JsProof.Test262.SmIterationGc.approved_iff
#print axioms JsProof.Test262.SmIterationGc.Pass
#print axioms JsProof.Test262.SmIterationGc.verified
#print axioms JsProof.Test262.SmIterationGc.Pass.replay
