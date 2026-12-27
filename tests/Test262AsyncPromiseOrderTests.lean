import Test262Reflexivity
import Test262AsyncPromiseOrder
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseOrder.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some s := f.run | return "blocked"
  if f.complete s then return "passed"
  if !s.world.tasks.queue.isEmpty then return "unfinished"
  let notices := s.world.host.reports
  if notices.isEmpty then
    if !s.world.tasks.unhandled.isEmpty then return "unhandled"
    if !s.progress then return "pending"
    return "missing"
  if notices == [Async.undef,Async.undef] then return "double"
  if notices.length == 2 && !notices.contains Async.undef then return "doubleFailure"
  if notices.length == 1 && notices != [Async.undef] then return "failed"
  if notices == [Async.undef] then
    if !s.entries.any Entry.notice then return "masked"
    if !s.progress then return "uncovered"
    if !(PromiseMethod.successive 0 s.world.sequence) then return "misordered"
    if !s.entries.any (Entry.probes checkedSequence) then return "missingProbe"
  return "inconclusive"

private def src_emptyAll := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem emptyAll : verdict false src_emptyAll = "passed" := by kernel_rfl

private def src_emptySettled := "let sequence=[];Promise.allSettled([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem emptySettled : verdict false src_emptySettled = "passed" := by kernel_rfl

private def src_pendingRace := "let sequence=[];Promise.race([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem pendingRace : verdict false src_pendingRace = "pending" := by kernel_rfl

private def src_pendingAll := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.all([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem pendingAll : verdict false src_pendingAll = "pending" := by kernel_rfl

private def src_pendingAny := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.any([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem pendingAny : verdict false src_pendingAny = "uncovered" := by kernel_rfl

private def src_retainedLoser := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.race([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem retainedLoser : verdict false src_retainedLoser = "passed" := by kernel_rfl

private def src_retainedSecond := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.race([p2,p1]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem retainedSecond : verdict false src_retainedSecond = "passed" := by kernel_rfl

private def src_wrongResult := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.race([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongResult : verdict false src_wrongResult = "failed" := by kernel_rfl

private def src_unrelatedPending := "var p=new Promise(function(){});let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem unrelatedPending : verdict false src_unrelatedPending = "uncovered" := by kernel_rfl

private def src_pendingClient := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);p1.then(()=>{sequence.push(3);});Promise.race([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem pendingClient : verdict false src_pendingClient = "uncovered" := by kernel_rfl

private def src_twoSettled := "let sequence=[];Promise.allSettled([Promise.resolve(1),Promise.reject(2)]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem twoSettled : verdict false src_twoSettled = "passed" := by kernel_rfl

private def src_duplicateInput := "let p=Promise.resolve(2);let sequence=[];Promise.allSettled([p,p]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem duplicateInput : verdict false src_duplicateInput = "passed" := by kernel_rfl

private def src_allRejected := "let p1=Promise.reject(\"a\"),p2=Promise.reject(\"b\");let sequence=[1];Promise.any([p1,p2]).then(()=>{throw new Test262Error('bad');},outcome=>{assert(outcome instanceof AggregateError);assert.sameValue(outcome.errors.length,2);assert.sameValue(outcome.errors[0],\"a\");assert.sameValue(outcome.errors[1],\"b\");checkSequence(sequence);}).then($DONE,$DONE);"
theorem allRejected : verdict false src_allRejected = "passed" := by kernel_rfl

private def src_wrongError := "let p1=Promise.reject(\"a\"),p2=Promise.reject(\"b\");let sequence=[1];Promise.any([p1,p2]).then(()=>{throw new Test262Error('bad');},outcome=>{assert(outcome instanceof AggregateError);assert.sameValue(outcome.errors.length,2);assert.sameValue(outcome.errors[0],\"b\");assert.sameValue(outcome.errors[1],\"b\");checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongError : verdict false src_wrongError = "failed" := by kernel_rfl

private def src_wrongCount := "let p1=Promise.reject(\"a\"),p2=Promise.reject(\"b\");let sequence=[1];Promise.any([p1,p2]).then(()=>{throw new Test262Error('bad');},outcome=>{assert(outcome instanceof AggregateError);assert.sameValue(outcome.errors.length,1);assert.sameValue(outcome.errors[0],\"a\");assert.sameValue(outcome.errors[1],\"b\");checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongCount : verdict false src_wrongCount = "failed" := by kernel_rfl

private def src_emptyAny := "let sequence=[1];Promise.any([]).catch(outcome=>{assert(outcome instanceof AggregateError);assert.sameValue(outcome.errors.length,0);checkSequence(sequence);}).then($DONE,$DONE);"
theorem emptyAny : verdict false src_emptyAny = "passed" := by kernel_rfl

private def src_caught := "let sequence=[];let a=Promise.reject(7); Promise.race([a]).catch(result=>{assert.sameValue(result,7);sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem caught : verdict false src_caught = "passed" := by kernel_rfl

private def src_maskedFailure := "let sequence=[1];Promise.all([]).then(()=>{checkSequence(sequence);});Promise.reject().then($DONE,$DONE);"
theorem maskedFailure : verdict false src_maskedFailure = "masked" := by kernel_rfl

private def src_double := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE).then($DONE,$DONE);"
theorem double : verdict false src_double = "double" := by kernel_rfl

private def src_noNotice := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);});"
theorem noNotice : verdict false src_noNotice = "missing" := by kernel_rfl

private def src_unhandled := "let sequence=[];Promise.all([]).then(()=>{sequence.push(2);checkSequence(sequence);});"
theorem unhandled : verdict false src_unhandled = "unhandled" := by kernel_rfl

private def src_earlyThrow := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);throw new Test262Error(\"failure\");}).then($DONE,$DONE);"
theorem earlyThrow : verdict false src_earlyThrow = "failed" := by kernel_rfl

private def src_earlyMismatch := "let sequence=[];Promise.all([]).then(()=>{sequence.push(4);checkSequence(sequence);}).then($DONE,$DONE);"
theorem earlyMismatch : verdict false src_earlyMismatch = "failed" := by kernel_rfl

private def src_badTail := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);sequence.push(7);}).then($DONE,$DONE);"
theorem badTail : verdict false src_badTail = "misordered" := by kernel_rfl

private def src_noProbe := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);}).then($DONE,$DONE);"
theorem noProbe : verdict false src_noProbe = "missingProbe" := by kernel_rfl

private def src_firstWin := "let sequence=[];let a=Promise.resolve(1);Promise.race([a]).then(()=>{sequence.push(2);checkSequence(sequence);}).catch($DONE);a.then(()=>{sequence.push(1);}).then(()=>{sequence.push(3);checkSequence(sequence);}).then($DONE,$DONE);"
theorem firstWin : verdict false src_firstWin = "passed" := by kernel_rfl

private def src_wrongOrder := "let sequence=[];let a=Promise.resolve(1);Promise.race([a]).then(()=>{sequence.push(1);checkSequence(sequence);}).catch($DONE);a.then(()=>{sequence.push(1);}).then(()=>{sequence.push(3);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongOrder : verdict false src_wrongOrder = "doubleFailure" := by kernel_rfl

private def src_wrongExtraTick := "let sequence=[];let a=Promise.resolve(1);Promise.race([a]).then(()=>{sequence.push(2);checkSequence(sequence);}).catch($DONE);a.then(()=>{}).then(()=>{sequence.push(1);}).then(()=>{sequence.push(3);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongExtraTick : verdict false src_wrongExtraTick = "doubleFailure" := by kernel_rfl

private def src_nestedArray := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);return checkSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,true,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem nestedArray : verdict true src_nestedArray = "passed" := by kernel_rfl

private def src_lostReturn := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);checkSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,true,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem lostReturn : verdict true src_lostReturn = "failed" := by kernel_rfl

private def src_wrongEntry := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);return checkSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,false,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongEntry : verdict true src_wrongEntry = "failed" := by kernel_rfl

private def src_wrongLength := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);return checkSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongLength : verdict true src_wrongLength = "failed" := by kernel_rfl

private def src_helperMismatch := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);return checkSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,true,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem helperMismatch : verdict false src_helperMismatch = "unsupported" := by kernel_rfl

private def src_helperSurplus := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem helperSurplus : verdict true src_helperSurplus = "unsupported" := by kernel_rfl

private def src_wrongReturn := "let sequence=[1];let a=Promise.resolve(1),b=Promise.resolve(2);Promise.all([a.then(()=>{sequence.push(2);return\ncheckSequence(sequence);}),Promise.race([a,b]).then(()=>{sequence.push(4);return checkSequence(sequence);}),b.then(()=>{sequence.push(3);return checkSequence(sequence);})]).then(result=>{assert.compareArray(result,[true,true,true]);checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongReturn : verdict true src_wrongReturn = "unsupported" := by kernel_rfl

private def src_wrongThrow := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);throw\nnew Test262Error(\"failure\");}).then($DONE,$DONE);"
theorem wrongThrow : verdict false src_wrongThrow = "unsupported" := by kernel_rfl

private def src_arrowBreak := "let sequence=[];Promise.all([]).then(()\n=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem arrowBreak : verdict false src_arrowBreak = "unsupported" := by kernel_rfl

private def src_missingBinding := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.race([p3,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem missingBinding : verdict false src_missingBinding = "unsupported" := by kernel_rfl

private def src_lateBinding := "let sequence=[];let p1=new Promise(function(){}),p2=Promise.resolve(2);Promise.race([p,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);let p=Promise.resolve(2);"
theorem lateBinding : verdict false src_lateBinding = "unsupported" := by kernel_rfl

private def src_redeclare := "let sequence=[];let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem redeclare : verdict false src_redeclare = "unsupported" := by kernel_rfl

private def src_shadow := "let Promise=Promise.resolve(0);let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem shadow : verdict false src_shadow = "unsupported" := by kernel_rfl

private def src_shadowHandler := "let sequence=[];Promise.all([]).then(sequence=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem shadowHandler : verdict false src_shadowHandler = "unsupported" := by kernel_rfl

private def src_shadowDone := "let sequence=[];Promise.all([]).then($DONE=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem shadowDone : verdict false src_shadowDone = "unsupported" := by kernel_rfl

private def src_extraTail := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);$DONE();"
theorem extraTail : verdict false src_extraTail = "unsupported" := by kernel_rfl

private def src_duplicateParam := "let sequence=[];let p1=new Promise(function(resolve,resolve){}),p2=Promise.resolve(2);Promise.race([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem duplicateParam : verdict false src_duplicateParam = "unsupported" := by kernel_rfl

private def src_notAResolver := "let sequence=[];let p1=new Promise(function(_){resolve(2);}),p2=Promise.resolve(2);Promise.race([p1,p2]).then(result=>{sequence.push(1);assert.sameValue(result,2);checkSequence(sequence);}).then($DONE,$DONE);"
theorem notAResolver : verdict false src_notAResolver = "unsupported" := by kernel_rfl

private def src_leadingHole := "let sequence=[];Promise.all([,1]).then(()=>{sequence.push(1);checkSequence(sequence);}).then($DONE,$DONE);"
theorem leadingHole : verdict false src_leadingHole = "unsupported" := by kernel_rfl

private def src_misspelled := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1);checkSequences(sequence);}).then($DONE,$DONE);"
theorem misspelled : verdict false src_misspelled = "unsupported" := by kernel_rfl

private def src_wrongSpelling := "let p1=Promise.reject(\"a\"),p2=Promise.reject(\"b\");let sequence=[1];Promise.any([p1,p2]).then(()=>{throw new Test262Error('bad');},outcome=>{assert(outcome instanceof RangeError);assert.sameValue(outcome.errors.length,2);assert.sameValue(outcome.errors[0],\"a\");assert.sameValue(outcome.errors[1],\"b\");checkSequence(sequence);}).then($DONE,$DONE);"
theorem wrongSpelling : verdict false src_wrongSpelling = "unsupported" := by kernel_rfl

private def src_numeric := "let sequence=[];Promise.all([]).then(()=>{sequence.push(01);checkSequence(sequence);}).then($DONE,$DONE);"
theorem numeric : verdict false src_numeric = "unsupported" := by kernel_rfl

private def src_coercion := "let sequence=[];Promise.all([]).then(()=>{sequence.push({});checkSequence(sequence);}).then($DONE,$DONE);"
theorem coercion : verdict false src_coercion = "unsupported" := by kernel_rfl

private def src_attachedPoint := "let sequence=[];Promise.all([]).then(()=>{sequence.push(1.constructor);checkSequence(sequence);}).then($DONE,$DONE);"
theorem attachedPoint : verdict false src_attachedPoint = "unsupported" := by kernel_rfl

private def finish (src : String) : Option State := do
  let .ok ts := lexAll src | none
  let f ← parse false ts
  f.run

private def pending : Option (List Nat) := do
  let s ← finish src_retainedLoser
  return (List.range s.world.tasks.fresh).filter fun i =>
    match s.world.tasks.lookup i with
    | some (.pending _) => true
    | _ => false

theorem originalAndChild : pending = some [0,3] := by kernel_rfl

theorem beforeThrow : (finish src_earlyThrow).map (fun s => s.world.sequence) =
    some [PromiseMethod.number 1] := by kernel_rfl

end JsProof.Test262.AsyncPromiseOrder.Tests

#print axioms JsProof.Test262.AsyncPromiseOrder.Test
#print axioms JsProof.Test262.AsyncPromiseOrder.Command
#print axioms JsProof.Test262.AsyncPromiseOrder.Handler
#print axioms JsProof.Test262.AsyncPromiseOrder.Link
#print axioms JsProof.Test262.AsyncPromiseOrder.Link.choose
#print axioms JsProof.Test262.AsyncPromiseOrder.Leaf
#print axioms JsProof.Test262.AsyncPromiseOrder.Origin
#print axioms JsProof.Test262.AsyncPromiseOrder.Term
#print axioms JsProof.Test262.AsyncPromiseOrder.Argument
#print axioms JsProof.Test262.AsyncPromiseOrder.Expression
#print axioms JsProof.Test262.AsyncPromiseOrder.Statement
#print axioms JsProof.Test262.AsyncPromiseOrder.File
#print axioms JsProof.Test262.AsyncPromiseOrder.Group
#print axioms JsProof.Test262.AsyncPromiseOrder.Group.value
#print axioms JsProof.Test262.AsyncPromiseOrder.Route
#print axioms JsProof.Test262.AsyncPromiseOrder.Listener
#print axioms JsProof.Test262.AsyncPromiseOrder.Listener.tag
#print axioms JsProof.Test262.AsyncPromiseOrder.Entry
#print axioms JsProof.Test262.AsyncPromiseOrder.Entry.job
#print axioms JsProof.Test262.AsyncPromiseOrder.State
#print axioms JsProof.Test262.AsyncPromiseOrder.State.replace
#print axioms JsProof.Test262.AsyncPromiseOrder.Eval
#print axioms JsProof.Test262.AsyncPromiseOrder.Rows
#print axioms JsProof.Test262.AsyncPromiseOrder.row
#print axioms JsProof.Test262.AsyncPromiseOrder.State.rows
#print axioms JsProof.Test262.AsyncPromiseOrder.leaf
#print axioms JsProof.Test262.AsyncPromiseOrder.State.listen
#print axioms JsProof.Test262.AsyncPromiseOrder.chain
#print axioms JsProof.Test262.AsyncPromiseOrder.arguments
#print axioms JsProof.Test262.AsyncPromiseOrder.State.makeGroup
#print axioms JsProof.Test262.AsyncPromiseOrder.State.reserve
#print axioms JsProof.Test262.AsyncPromiseOrder.State.enroll
#print axioms JsProof.Test262.AsyncPromiseOrder.register
#print axioms JsProof.Test262.AsyncPromiseOrder.empty
#print axioms JsProof.Test262.AsyncPromiseOrder.complete
#print axioms JsProof.Test262.AsyncPromiseOrder.collect
#print axioms JsProof.Test262.AsyncPromiseOrder.reuse
#print axioms JsProof.Test262.AsyncPromiseOrder.fresh
#print axioms JsProof.Test262.AsyncPromiseOrder.empty_race
#print axioms JsProof.Test262.AsyncPromiseOrder.installed
#print axioms JsProof.Test262.AsyncPromiseOrder.begin
#print axioms JsProof.Test262.AsyncPromiseOrder.evaluate
#print axioms JsProof.Test262.AsyncPromiseOrder.State.push
#print axioms JsProof.Test262.AsyncPromiseOrder.State.init
#print axioms JsProof.Test262.AsyncPromiseOrder.store
#print axioms JsProof.Test262.AsyncPromiseOrder.execute
#print axioms JsProof.Test262.AsyncPromiseOrder.launch
#print axioms JsProof.Test262.AsyncPromiseOrder.File.start
#print axioms JsProof.Test262.AsyncPromiseOrder.ValuesOf
#print axioms JsProof.Test262.AsyncPromiseOrder.arguments_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.collection_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.allResults
#print axioms JsProof.Test262.AsyncPromiseOrder.propose
#print axioms JsProof.Test262.AsyncPromiseOrder.element
#print axioms JsProof.Test262.AsyncPromiseOrder.first
#print axioms JsProof.Test262.AsyncPromiseOrder.expected
#print axioms JsProof.Test262.AsyncPromiseOrder.agrees
#print axioms JsProof.Test262.AsyncPromiseOrder.element_at
#print axioms JsProof.Test262.AsyncPromiseOrder.race_first
#print axioms JsProof.Test262.AsyncPromiseOrder.already_won
#print axioms JsProof.Test262.AsyncPromiseOrder.agrees_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.State.find
#print axioms JsProof.Test262.AsyncPromiseOrder.arraySame
#print axioms JsProof.Test262.AsyncPromiseOrder.test
#print axioms JsProof.Test262.AsyncPromiseOrder.checked
#print axioms JsProof.Test262.AsyncPromiseOrder.block
#print axioms JsProof.Test262.AsyncPromiseOrder.callback
#print axioms JsProof.Test262.AsyncPromiseOrder.client
#print axioms JsProof.Test262.AsyncPromiseOrder.absent
#print axioms JsProof.Test262.AsyncPromiseOrder.fail_preserves
#print axioms JsProof.Test262.AsyncPromiseOrder.sequence_result
#print axioms JsProof.Test262.AsyncPromiseOrder.callback_throw
#print axioms JsProof.Test262.AsyncPromiseOrder.findListener
#print axioms JsProof.Test262.AsyncPromiseOrder.decode
#print axioms JsProof.Test262.AsyncPromiseOrder.respond
#print axioms JsProof.Test262.AsyncPromiseOrder.record
#print axioms JsProof.Test262.AsyncPromiseOrder.State.advance
#print axioms JsProof.Test262.AsyncPromiseOrder.handle
#print axioms JsProof.Test262.AsyncPromiseOrder.pop
#print axioms JsProof.Test262.AsyncPromiseOrder.engine
#print axioms JsProof.Test262.AsyncPromiseOrder.File.run
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution
#print axioms JsProof.Test262.AsyncPromiseOrder.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseOrder.found
#print axioms JsProof.Test262.AsyncPromiseOrder.decoded
#print axioms JsProof.Test262.AsyncPromiseOrder.handle_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.kind
#print axioms JsProof.Test262.AsyncPromiseOrder.delivered
#print axioms JsProof.Test262.AsyncPromiseOrder.waiting
#print axioms JsProof.Test262.AsyncPromiseOrder.allowed
#print axioms JsProof.Test262.AsyncPromiseOrder.completed
#print axioms JsProof.Test262.AsyncPromiseOrder.State.progress
#print axioms JsProof.Test262.AsyncPromiseOrder.Entry.chosen
#print axioms JsProof.Test262.AsyncPromiseOrder.Entry.notice
#print axioms JsProof.Test262.AsyncPromiseOrder.checkedSequence
#print axioms JsProof.Test262.AsyncPromiseOrder.checkedArray
#print axioms JsProof.Test262.AsyncPromiseOrder.Entry.probes
#print axioms JsProof.Test262.AsyncPromiseOrder.State.hostOK
#print axioms JsProof.Test262.AsyncPromiseOrder.File.complete
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Success
#print axioms JsProof.Test262.AsyncPromiseOrder.File.check
#print axioms JsProof.Test262.AsyncPromiseOrder.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.refl
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.replace
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.trans
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.listen
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.chain
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.reserve
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.enroll
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.register
#print axioms JsProof.Test262.AsyncPromiseOrder.close_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.collect
#print axioms JsProof.Test262.AsyncPromiseOrder.Safe
#print axioms JsProof.Test262.AsyncPromiseOrder.safe_leaf
#print axioms JsProof.Test262.AsyncPromiseOrder.ValuesOf.setup
#print axioms JsProof.Test262.AsyncPromiseOrder.safe_begin
#print axioms JsProof.Test262.AsyncPromiseOrder.safe_eval
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.push
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.init
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.store
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.execute
#print axioms JsProof.Test262.AsyncPromiseOrder.Setup.launch
#print axioms JsProof.Test262.AsyncPromiseOrder.block_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.callback_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.client_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.element_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.response_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.handle_effect
#print axioms JsProof.Test262.AsyncPromiseOrder.job_effects
#print axioms JsProof.Test262.AsyncPromiseOrder.job_promises
#print axioms JsProof.Test262.AsyncPromiseOrder.settled
#print axioms JsProof.Test262.AsyncPromiseOrder.fifo
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution.measured
#print axioms JsProof.Test262.AsyncPromiseOrder.Log
#print axioms JsProof.Test262.AsyncPromiseOrder.Sequence
#print axioms JsProof.Test262.AsyncPromiseOrder.Journal
#print axioms JsProof.Test262.AsyncPromiseOrder.Journal.total
#print axioms JsProof.Test262.AsyncPromiseOrder.Journal.located
#print axioms JsProof.Test262.AsyncPromiseOrder.history
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution.journal
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Execution.cut
#print axioms JsProof.Test262.AsyncPromiseOrder.every
#print axioms JsProof.Test262.AsyncPromiseOrder.exists_of_any
#print axioms JsProof.Test262.AsyncPromiseOrder.negative
#print axioms JsProof.Test262.AsyncPromiseOrder.tag_eq
#print axioms JsProof.Test262.AsyncPromiseOrder.State.Loser
#print axioms JsProof.Test262.AsyncPromiseOrder.State.Delivered
#print axioms JsProof.Test262.AsyncPromiseOrder.delivered_ok
#print axioms JsProof.Test262.AsyncPromiseOrder.waiting_ok
#print axioms JsProof.Test262.AsyncPromiseOrder.pending_only
#print axioms JsProof.Test262.AsyncPromiseOrder.nth
#print axioms JsProof.Test262.AsyncPromiseOrder.successive_at
#print axioms JsProof.Test262.AsyncPromiseOrder.empty_of
#print axioms JsProof.Test262.AsyncPromiseOrder.notice_ok
#print axioms JsProof.Test262.AsyncPromiseOrder.State.Progress
#print axioms JsProof.Test262.AsyncPromiseOrder.State.progress_ok
#print axioms JsProof.Test262.AsyncPromiseOrder.State.Host
#print axioms JsProof.Test262.AsyncPromiseOrder.State.accepted
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Post
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseOrder.Tokens
#print axioms JsProof.Test262.AsyncPromiseOrder.Reader
#print axioms JsProof.Test262.AsyncPromiseOrder.lexAll
#print axioms JsProof.Test262.AsyncPromiseOrder.scalar
#print axioms JsProof.Test262.AsyncPromiseOrder.arrayBody
#print axioms JsProof.Test262.AsyncPromiseOrder.sequencePush
#print axioms JsProof.Test262.AsyncPromiseOrder.sequenceCheck
#print axioms JsProof.Test262.AsyncPromiseOrder.Style
#print axioms JsProof.Test262.AsyncPromiseOrder.closure
#print axioms JsProof.Test262.AsyncPromiseOrder.argument
#print axioms JsProof.Test262.AsyncPromiseOrder.same
#print axioms JsProof.Test262.AsyncPromiseOrder.assertion
#print axioms JsProof.Test262.AsyncPromiseOrder.commands
#print axioms JsProof.Test262.AsyncPromiseOrder.handler
#print axioms JsProof.Test262.AsyncPromiseOrder.link
#print axioms JsProof.Test262.AsyncPromiseOrder.links
#print axioms JsProof.Test262.AsyncPromiseOrder.payload
#print axioms JsProof.Test262.AsyncPromiseOrder.executor
#print axioms JsProof.Test262.AsyncPromiseOrder.readLeaf
#print axioms JsProof.Test262.AsyncPromiseOrder.term
#print axioms JsProof.Test262.AsyncPromiseOrder.expression
#print axioms JsProof.Test262.AsyncPromiseOrder.originValue
#print axioms JsProof.Test262.AsyncPromiseOrder.declaration
#print axioms JsProof.Test262.AsyncPromiseOrder.declarations
#print axioms JsProof.Test262.AsyncPromiseOrder.statement
#print axioms JsProof.Test262.AsyncPromiseOrder.statements
#print axioms JsProof.Test262.AsyncPromiseOrder.usesCompare
#print axioms JsProof.Test262.AsyncPromiseOrder.parse
#print axioms JsProof.Test262.AsyncPromiseOrder.parsed
#print axioms JsProof.Test262.AsyncPromiseOrder.Pass
#print axioms JsProof.Test262.AsyncPromiseOrder.pass
#print axioms JsProof.Test262.AsyncPromiseOrder.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseOrder.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseOrder.successive_prefix
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Success.boundaries
#print axioms JsProof.Test262.AsyncPromiseOrder.passed_check
#print axioms JsProof.Test262.AsyncPromiseOrder.File.Success.host_trace
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.emptyAll
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.emptySettled
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.pendingRace
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.pendingAll
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.pendingAny
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.retainedLoser
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.retainedSecond
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongResult
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.unrelatedPending
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.pendingClient
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.twoSettled
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.duplicateInput
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.allRejected
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongError
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongCount
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.emptyAny
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.caught
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.maskedFailure
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.double
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.noNotice
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.unhandled
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.earlyThrow
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.earlyMismatch
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.badTail
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.noProbe
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.firstWin
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongExtraTick
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.nestedArray
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.lostReturn
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongEntry
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongLength
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.helperMismatch
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.helperSurplus
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongReturn
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongThrow
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.arrowBreak
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.missingBinding
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.lateBinding
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.redeclare
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.shadow
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.shadowHandler
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.shadowDone
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.extraTail
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.duplicateParam
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.notAResolver
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.leadingHole
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.misspelled
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.wrongSpelling
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.numeric
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.coercion
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.attachedPoint
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.originalAndChild
#print axioms JsProof.Test262.AsyncPromiseOrder.Tests.beforeThrow
