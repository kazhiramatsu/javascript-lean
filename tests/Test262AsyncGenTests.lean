import Test262Reflexivity
import Test262AsyncGenDelegate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGen.Tests
open Values


private def read (source : String) : Option Program := do
  let .ok ts := lexAll source | none
  parse ts

private def status (source : String) (n : Nat := 128) : Option Async.Verdict := do
  let p ← read source
  let t ← p.run n
  return t.verdict

private def events (source : String) : Option (List Event) := do
  let p ← read source
  let t ← p.run 128
  return t.trace

theorem status_refutes {source : String} {v : Async.Verdict} {p : Program}
    (parsed : read source = some p) (observed : status source = some v)
    (bad : v ≠ .complete) : ¬ p.Passes := by
  unfold status at observed
  rw [parsed] at observed
  change (p.run 128 >>= fun t => some t.verdict) = _ at observed
  cases run : p.run 128 with
  | none => rw [run] at observed; cases observed
  | some t =>
    rw [run] at observed
    cases observed
    exact Program.refute run bad

private def single := "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem single_status : status single = some .complete := by kernel_rfl

private def functionSingle := "var iterCount = 0;\nasync function fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem functionSingle_status : status functionSingle = some .complete := by kernel_rfl

private def empty := "var iterCount = 0;\nasync function* fn() {\n  for await (let [x] of []) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 0), $DONE)\n  .then($DONE, $DONE);"
theorem empty_status : status empty = some .complete := by kernel_rfl

private def holes := "var iterCount = 0;\nasync function* fn() {\n  for await (let [x = 7] of [[],[,],[undefined],[7]]) {\n    assert.sameValue(x,7);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 4), $DONE)\n  .then($DONE, $DONE);"
theorem holes_status : status holes = some .complete := by kernel_rfl

private def nullValue := "var iterCount = 0;\nasync function fn() {\n  for await (var [x = 7] of [[null]]) {\n    assert.sameValue(x,null);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem nullValue_status : status nullValue = some .complete := by kernel_rfl

private def nestedObject := "var iterCount = 0;\nasync function* fn() {\n  for await (const {w: [x, y, z] = [1, 2, 3]} of [{}]) {\n    assert.sameValue(y,2); assert.sameValue(z,3);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem nestedObject_status : status nestedObject = some .complete := by kernel_rfl

private def renamed := "var iterCount = 0;\nasync function* fn() {\n  for await (let {x:y} of [{x:23}]) {\n    assert.sameValue(y,23); assert.throws(ReferenceError,function() { x; });\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem renamed_status : status renamed = some .complete := by kernel_rfl

private def outerAssigned := "let y; var iterCount = 0;\nasync function fn() {\n  for await ({x:y} of [{x:3}]) {\n    assert.sameValue(y,3);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem outerAssigned_status : status outerAssigned = some .complete := by kernel_rfl

private def throwsType := "async function* fn() {\n  for await (const [[x]] of [[null]]) { return; }\n}\nfn().next()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, TypeError); })\n  .then($DONE, $DONE);"
theorem throwsType_status : status throwsType = some .complete := by kernel_rfl

private def throwsRef := "async function fn() {\n  for await (var [x = unresolvableReference] of [[]]) { return; }\n}\nfn()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem throwsRef_status : status throwsRef = some .complete := by kernel_rfl

private def elisionClosed := "const iter = (function* () { yield; yield; })();\nasync function* fn() {\n  for await (const [,] of [iter]) { return; }\n}\nfn().next()\n  .then(() => { assert.sameValue(iter.next().done, true); })\n  .then($DONE, $DONE);"
theorem elisionClosed_status : status elisionClosed = some .complete := by kernel_rfl

private def restConsumed := "const iter = (function* () { yield; yield; })();\nasync function fn() {\n  for await (const [...xs] of [iter]) { return; }\n}\nfn()\n  .then(() => { assert.sameValue(iter.next().done, true); })\n  .then($DONE, $DONE);"
theorem restConsumed_status : status restConsumed = some .complete := by kernel_rfl

private def wrongDefault := "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 7] of [[null]]) {\n    assert.sameValue(x,7);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem wrongDefault_status : status wrongDefault = some .assertion := by kernel_rfl
theorem wrongDefault_refutes {p : Program} (h : read wrongDefault = some p) : ¬ p.Passes :=
  status_refutes h wrongDefault_status (by intro e; cases e)

private def wrongCounter := "var iterCount = 0;\nasync function* fn() {\n  for await (const [x] of [[1],[2]]) {\n    \n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem wrongCounter_status : status wrongCounter = some .assertion := by kernel_rfl
theorem wrongCounter_refutes {p : Program} (h : read wrongCounter = some p) : ¬ p.Passes :=
  status_refutes h wrongCounter_status (by intro e; cases e)

private def wrongError := "async function* fn() {\n  for await (let [[x]] of [[null]]) { return; }\n}\nfn().next()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem wrongError_status : status wrongError = some .assertion := by kernel_rfl
theorem wrongError_refutes {p : Program} (h : read wrongError = some p) : ¬ p.Passes :=
  status_refutes h wrongError_status (by intro e; cases e)

private def wrongClose := "const iter = (function* () { yield; yield; })();\nasync function* fn() {\n  for await (const [,] of [iter]) { return; }\n}\nfn().next()\n  .then(() => { assert.sameValue(iter.next().done, false); })\n  .then($DONE, $DONE);"
theorem wrongClose_status : status wrongClose = some .assertion := by kernel_rfl
theorem wrongClose_refutes {p : Program} (h : read wrongClose = some p) : ¬ p.Passes :=
  status_refutes h wrongClose_status (by intro e; cases e)

private def wrongScope := "let x; var iterCount = 0;\nasync function* fn() {\n  for await (let {x:y} of [{x:23}]) {\n    assert.sameValue(y,23); assert.throws(ReferenceError,function() { x; });\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem wrongScope_status : status wrongScope = some .assertion := by kernel_rfl
theorem wrongScope_refutes {p : Program} (h : read wrongScope = some p) : ¬ p.Passes :=
  status_refutes h wrongScope_status (by intro e; cases e)

private def didNotReject := "async function fn() {\n  for await (let [x = unresolvableReference] of [[1]]) { return; }\n}\nfn()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem didNotReject_status : status didNotReject = some .failure := by kernel_rfl
theorem didNotReject_refutes {p : Program} (h : read didNotReject = some p) : ¬ p.Passes :=
  status_refutes h didNotReject_status (by intro e; cases e)

theorem single_trace : events single = some [
    .create,.request 0,.pull false,.unwrap,.resume,.pull true,.unwrap,.resume,
    .reply 0 none,.inspect,.notify] := by kernel_rfl

theorem function_trace : events functionSingle = some [
    .beginCall,.pull false,.unwrap,.resume,.pull true,.unwrap,.resume,
    .reply 0 none,.inspect,.notify] := by kernel_rfl

theorem throw_trace : events throwsType = some [
    .create,.request 0,.pull false,.unwrap,.resume,
    .close (some .typeError),.closed,.reply 0 (some .typeError),.inspect,.notify] := by kernel_rfl

theorem return_trace : events elisionClosed = some [
    .create,.request 0,.pull false,.unwrap,.resume,
    .close none,.closed,.reply 0 none,.inspect,.notify] := by kernel_rfl

theorem insufficient : status single 5 = none := by kernel_rfl
theorem enough : status single 6 = some .complete := by kernel_rfl
theorem done_loop : status empty 4 = some .complete := by kernel_rfl
theorem awaited_close : status throwsType 4 = none := by kernel_rfl
theorem complete_close : status throwsType 5 = some .complete := by kernel_rfl

private def readResult (s : World) (id : Nat) : Option IteratorResult := do
  let .settled (.fulfilled (.object n)) ← s.tasks.lookup id | none
  s.result n

private def multiple : Option (List Event × List (Option IteratorResult)) := do
  let p ← read single
  let a ← launch p
  let b ← request .generator a
  let c ← drain p b 20
  let d ← request .generator c
  return (d.trace,[readResult d 0,readResult d 5,readResult d 8])

theorem queued_and_post_completion : multiple = some ([
    .create,.request 0,.pull false,.request 5,.unwrap,.resume,.pull true,.unwrap,.resume,
    .reply 0 none,.reply 5 none,.inspect,.notify,.request 8,.reply 8 none],
    [some ⟨Async.undef,true⟩,some ⟨Async.undef,true⟩,some ⟨Async.undef,true⟩]) := by kernel_rfl

private def firstRejects : Option (List Event × Option Fault × Option IteratorResult) := do
  let p ← read throwsType
  let a ← launch p
  let b ← request .generator a
  let c ← drain p b 20
  let .settled (.rejected v) ← c.tasks.lookup 0 | none
  return (c.trace,c.fault v,readResult c 5)

theorem rejected_head_then_done : firstRejects = some ([
    .create,.request 0,.pull false,.request 5,.unwrap,.resume,.close (some .typeError),
    .closed,.reply 0 (some .typeError),.reply 5 none,.inspect,.notify],
    some .typeError,some ⟨Async.undef,true⟩) := by kernel_rfl

theorem rejects_missingNext : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_repeatNext : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_extraParam : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next(7)\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_wrongFunctionKind : (read "var iterCount = 0;\nasync function fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_lineBeforeFn : (read "var iterCount = 0;\nasync\n function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_lineBeforeArrow : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(()\n=> assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_commaAfterRest : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [...x,] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_minusRest : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [-x] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_varRedeclare : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x,x] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_missingAssignmentBinding : (read "var iterCount = 0;\nasync function* fn() {\n  for await ([x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_bindingShadow : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [iterCount] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_harnessShadow : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [assert] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_dollarShadow : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [$DONE] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_protoOverride : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [{__proto__: []}]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_symbolOverride : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [{[Symbol.iterator]:1}]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_thenable : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [{then:1}]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_unknownAssertion : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(u,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_wrongComparison : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23.1);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_wrongIncrement : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 2;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_customNext : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().throw()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_loops : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1; break;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_suffix : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE); $DONE();").isNone = true := by kernel_rfl

theorem rejects_differentCatch : (read "var iterCount = 0;\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, undefined);").isNone = true := by kernel_rfl

theorem rejects_extraToken : (read "var iterCount = 0; }\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

private def delegated_single := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_single_status : status delegated_single = some .complete := by kernel_rfl

private def delegated_functionSingle := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; })();\nasync function fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_functionSingle_status : status delegated_functionSingle = some .complete := by kernel_rfl

private def delegated_empty := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* []; })();\nasync function* fn() {\n  for await (let [x] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 0), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_empty_status : status delegated_empty = some .complete := by kernel_rfl

private def delegated_holes := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[],[,],[undefined],[7]]; })();\nasync function* fn() {\n  for await (let [x = 7] of asyncIter) {\n    assert.sameValue(x,7);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 4), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_holes_status : status delegated_holes = some .complete := by kernel_rfl

private def delegated_nullValue := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[null]]; })();\nasync function fn() {\n  for await (var [x = 7] of asyncIter) {\n    assert.sameValue(x,null);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_nullValue_status : status delegated_nullValue = some .complete := by kernel_rfl

private def delegated_nestedObject := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [{}]; })();\nasync function* fn() {\n  for await (const {w: [x, y, z] = [1, 2, 3]} of asyncIter) {\n    assert.sameValue(y,2); assert.sameValue(z,3);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_nestedObject_status : status delegated_nestedObject = some .complete := by kernel_rfl

private def delegated_renamed := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [{x:23}]; })();\nasync function* fn() {\n  for await (let {x:y} of asyncIter) {\n    assert.sameValue(y,23); assert.throws(ReferenceError,function() { x; });\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_renamed_status : status delegated_renamed = some .complete := by kernel_rfl

private def delegated_outerAssigned := "let y; var iterCount = 0;\nvar asyncIter = (async function*() { yield* [{x:3}]; })();\nasync function fn() {\n  for await ({x:y} of asyncIter) {\n    assert.sameValue(y,3);\n    iterCount += 1;\n  }\n}\nfn()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_outerAssigned_status : status delegated_outerAssigned = some .complete := by kernel_rfl

private def delegated_throwsType := "var asyncIter = (async function*() { yield* [[null]]; })();\nasync function* fn() {\n  for await (const [[x]] of asyncIter) { return; }\n}\nfn().next()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, TypeError); })\n  .then($DONE, $DONE);"
theorem delegated_throwsType_status : status delegated_throwsType = some .complete := by kernel_rfl

private def delegated_throwsRef := "var asyncIter = (async function*() { yield* [[]]; })();\nasync function fn() {\n  for await (var [x = unresolvableReference] of asyncIter) { return; }\n}\nfn()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem delegated_throwsRef_status : status delegated_throwsRef = some .complete := by kernel_rfl

private def delegated_elisionClosed := "const iter = (function* () { yield; yield; })();\nvar asyncIter = (async function*() { yield* [iter]; })();\nasync function* fn() {\n  for await (const [,] of asyncIter) { return; }\n}\nfn().next()\n  .then(() => { assert.sameValue(iter.next().done, true); })\n  .then($DONE, $DONE);"
theorem delegated_elisionClosed_status : status delegated_elisionClosed = some .complete := by kernel_rfl

private def delegated_restConsumed := "const iter = (function* () { yield; yield; })();\nvar asyncIter = (async function*() { yield* [iter]; })();\nasync function fn() {\n  for await (const [...xs] of asyncIter) { return; }\n}\nfn()\n  .then(() => { assert.sameValue(iter.next().done, true); })\n  .then($DONE, $DONE);"
theorem delegated_restConsumed_status : status delegated_restConsumed = some .complete := by kernel_rfl

private def delegated_wrongDefault := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[null]]; })();\nasync function* fn() {\n  for await (const [x = 7] of asyncIter) {\n    assert.sameValue(x,7);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_wrongDefault_status : status delegated_wrongDefault = some .assertion := by kernel_rfl
theorem delegated_wrongDefault_refutes {p : Program} (h : read delegated_wrongDefault = some p) : ¬ p.Passes :=
  status_refutes h delegated_wrongDefault_status (by intro e; cases e)

private def delegated_wrongCounter := "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[1],[2]]; })();\nasync function* fn() {\n  for await (const [x] of asyncIter) {\n    \n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_wrongCounter_status : status delegated_wrongCounter = some .assertion := by kernel_rfl
theorem delegated_wrongCounter_refutes {p : Program} (h : read delegated_wrongCounter = some p) : ¬ p.Passes :=
  status_refutes h delegated_wrongCounter_status (by intro e; cases e)

private def delegated_wrongError := "var asyncIter = (async function*() { yield* [[null]]; })();\nasync function* fn() {\n  for await (let [[x]] of asyncIter) { return; }\n}\nfn().next()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem delegated_wrongError_status : status delegated_wrongError = some .assertion := by kernel_rfl
theorem delegated_wrongError_refutes {p : Program} (h : read delegated_wrongError = some p) : ¬ p.Passes :=
  status_refutes h delegated_wrongError_status (by intro e; cases e)

private def delegated_wrongClose := "const iter = (function* () { yield; yield; })();\nvar asyncIter = (async function*() { yield* [iter]; })();\nasync function* fn() {\n  for await (const [,] of asyncIter) { return; }\n}\nfn().next()\n  .then(() => { assert.sameValue(iter.next().done, false); })\n  .then($DONE, $DONE);"
theorem delegated_wrongClose_status : status delegated_wrongClose = some .assertion := by kernel_rfl
theorem delegated_wrongClose_refutes {p : Program} (h : read delegated_wrongClose = some p) : ¬ p.Passes :=
  status_refutes h delegated_wrongClose_status (by intro e; cases e)

private def delegated_wrongScope := "let x; var iterCount = 0;\nvar asyncIter = (async function*() { yield* [{x:23}]; })();\nasync function* fn() {\n  for await (let {x:y} of asyncIter) {\n    assert.sameValue(y,23); assert.throws(ReferenceError,function() { x; });\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);"
theorem delegated_wrongScope_status : status delegated_wrongScope = some .assertion := by kernel_rfl
theorem delegated_wrongScope_refutes {p : Program} (h : read delegated_wrongScope = some p) : ¬ p.Passes :=
  status_refutes h delegated_wrongScope_status (by intro e; cases e)

private def delegated_didNotReject := "var asyncIter = (async function*() { yield* [[1]]; })();\nasync function fn() {\n  for await (let [x = unresolvableReference] of asyncIter) { return; }\n}\nfn()\n  .then(_ => { throw new Test262Error(\"Expected rejection\"); },\n        ({constructor}) => { assert.sameValue(constructor, ReferenceError); })\n  .then($DONE, $DONE);"
theorem delegated_didNotReject_status : status delegated_didNotReject = some .failure := by kernel_rfl
theorem delegated_didNotReject_refutes {p : Program} (h : read delegated_didNotReject = some p) : ¬ p.Passes :=
  status_refutes h delegated_didNotReject_status (by intro e; cases e)

theorem delegated_single_trace : events delegated_single = some [
    .delegateStart,.create,.request 0,.delegateNext,.pull false,.unwrap,.publish false,.resume,
    .delegateNext,.pull true,.unwrap,.publish true,.resume,.reply 0 none,.inspect,.notify] := by kernel_rfl

theorem delegated_early_trace : events delegated_elisionClosed = some [
    .delegateStart,.create,.request 0,.delegateNext,.pull false,.unwrap,.publish false,.resume,
    .close none,.returnValue,.adapterClosed,.closed,.reply 0 none,.inspect,.notify] := by kernel_rfl

theorem delegated_exception_trace : events delegated_throwsType = some [
    .delegateStart,.create,.request 0,.delegateNext,.pull false,.unwrap,.publish false,.resume,
    .close (some .typeError),.returnValue,.adapterClosed,.closed,
    .reply 0 (some .typeError),.inspect,.notify] := by kernel_rfl

theorem delegated_insufficient : status delegated_single 7 = none := by kernel_rfl
theorem delegated_enough : status delegated_single 8 = some .complete := by kernel_rfl
theorem delegated_no_item : status delegated_empty 5 = some .complete := by kernel_rfl
theorem delegated_awaited_close : status delegated_throwsType 7 = none := by kernel_rfl
theorem delegated_complete_close : status delegated_throwsType 8 = some .complete := by kernel_rfl

theorem refuses_newlineYield : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield\n* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_notDelegated : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_emptyDelegate : (read "var iterCount = 0;\nvar asyncIter = (async function*() {  })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_wrongStream : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of [[]]) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_shadowStream : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; })();\nasync function* fn() {\n  for await (const [asyncIter] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_missingNew : (read "var iterCount = 0;\nvar asyncIter = (function*() { yield* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_duplicate : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; yield* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_awaitedElements : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [Promise.resolve([])]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_injectedAfterYield : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; $DONE(); })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_noCall : (read "var iterCount = 0;\nvar asyncIter = (async function*() { yield* [[]]; });\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem refuses_newlineInner : (read "var iterCount = 0;\nvar asyncIter = (async\nfunction*() { yield* [[]]; })();\nasync function* fn() {\n  for await (const [x = 23] of asyncIter) {\n    assert.sameValue(x,23);\n    iterCount += 1;\n  }\n}\nfn().next()\n  .then(() => assert.sameValue(iterCount, 1), $DONE)\n  .then($DONE, $DONE);").isNone = true := by kernel_rfl

end JsProof.Test262.AsyncGen.Tests

#print axioms JsProof.Test262.AsyncGen.Item
#print axioms JsProof.Test262.AsyncGen.Default
#print axioms JsProof.Test262.AsyncGen.Pattern
#print axioms JsProof.Test262.AsyncGen.Fault
#print axioms JsProof.Test262.AsyncGen.Assertion
#print axioms JsProof.Test262.AsyncGen.Body
#print axioms JsProof.Test262.AsyncGen.Observer
#print axioms JsProof.Test262.AsyncGen.Form
#print axioms JsProof.Test262.AsyncGen.Program
#print axioms JsProof.Test262.AsyncGen.Cursor
#print axioms JsProof.Test262.AsyncGen.Cursor.next
#print axioms JsProof.Test262.AsyncGen.Cursor.take
#print axioms JsProof.Test262.AsyncGen.Cursor.close
#print axioms JsProof.Test262.AsyncGen.Cursor.consume
#print axioms JsProof.Test262.AsyncGen.Cursor.stopped
#print axioms JsProof.Test262.AsyncGen.Cursor.early
#print axioms JsProof.Test262.AsyncGen.Cursor.early_closed
#print axioms JsProof.Test262.AsyncGen.Cursor.rest_finishes
#print axioms JsProof.Test262.AsyncGen.Env
#print axioms JsProof.Test262.AsyncGen.undefined
#print axioms JsProof.Test262.AsyncGen.property
#print axioms JsProof.Test262.AsyncGen.Matched
#print axioms JsProof.Test262.AsyncGen.Bind
#print axioms JsProof.Test262.AsyncGen.destructure
#print axioms JsProof.Test262.AsyncGen.init_undefined
#print axioms JsProof.Test262.AsyncGen.init_null
#print axioms JsProof.Test262.AsyncGen.require_object
#print axioms JsProof.Test262.AsyncGen.Phase
#print axioms JsProof.Test262.AsyncGen.Stream
#print axioms JsProof.Test262.AsyncGen.IteratorResult
#print axioms JsProof.Test262.AsyncGen.Tag
#print axioms JsProof.Test262.AsyncGen.Event
#print axioms JsProof.Test262.AsyncGen.World
#print axioms JsProof.Test262.AsyncGen.World.push
#print axioms JsProof.Test262.AsyncGen.World.alloc
#print axioms JsProof.Test262.AsyncGen.World.settle
#print axioms JsProof.Test262.AsyncGen.World.subscribe
#print axioms JsProof.Test262.AsyncGen.World.check
#print axioms JsProof.Test262.AsyncGen.World.report
#print axioms JsProof.Test262.AsyncGen.World.iterResult
#print axioms JsProof.Test262.AsyncGen.World.result
#print axioms JsProof.Test262.AsyncGen.World.reject
#print axioms JsProof.Test262.AsyncGen.World.fault
#print axioms JsProof.Test262.AsyncGen.World.wrap
#print axioms JsProof.Test262.AsyncGen.World.adapterPull
#print axioms JsProof.Test262.AsyncGen.World.pull
#print axioms JsProof.Test262.AsyncGen.World.publish
#print axioms JsProof.Test262.AsyncGen.World.closeArray
#print axioms JsProof.Test262.AsyncGen.World.closeDelegate
#print axioms JsProof.Test262.AsyncGen.World.close
#print axioms JsProof.Test262.AsyncGen.World.returnValue
#print axioms JsProof.Test262.AsyncGen.World.adapterClosed
#print axioms JsProof.Test262.AsyncGen.World.reply
#print axioms JsProof.Test262.AsyncGen.World.drainRequests
#print axioms JsProof.Test262.AsyncGen.World.finish
#print axioms JsProof.Test262.AsyncGen.fresh
#print axioms JsProof.Test262.AsyncGen.request
#print axioms JsProof.Test262.AsyncGen.consume
#print axioms JsProof.Test262.AsyncGen.observe
#print axioms JsProof.Test262.AsyncGen.handle
#print axioms JsProof.Test262.AsyncGen.launch
#print axioms JsProof.Test262.AsyncGen.step
#print axioms JsProof.Test262.AsyncGen.drain
#print axioms JsProof.Test262.AsyncGen.Program.run
#print axioms JsProof.Test262.AsyncGen.World.observed
#print axioms JsProof.Test262.AsyncGen.Stream.stopped
#print axioms JsProof.Test262.AsyncGen.World.verdict
#print axioms JsProof.Test262.AsyncGen.Program.check
#print axioms JsProof.Test262.AsyncGen.Tokens
#print axioms JsProof.Test262.AsyncGen.Reader
#print axioms JsProof.Test262.AsyncGen.lexAll
#print axioms JsProof.Test262.AsyncGen.take
#print axioms JsProof.Test262.AsyncGen.scalar
#print axioms JsProof.Test262.AsyncGen.simple
#print axioms JsProof.Test262.AsyncGen.distinct
#print axioms JsProof.Test262.AsyncGen.literal
#print axioms JsProof.Test262.AsyncGen.Target
#print axioms JsProof.Test262.AsyncGen.pattern
#print axioms JsProof.Test262.AsyncGen.Prelude
#print axioms JsProof.Test262.AsyncGen.prelude
#print axioms JsProof.Test262.AsyncGen.parse
#print axioms JsProof.Test262.AsyncGen.Quiesces
#print axioms JsProof.Test262.AsyncGen.drain_idle
#print axioms JsProof.Test262.AsyncGen.drain_next
#print axioms JsProof.Test262.AsyncGen.drain_sound
#print axioms JsProof.Test262.AsyncGen.Quiesces.replay
#print axioms JsProof.Test262.AsyncGen.Quiesces.deterministic
#print axioms JsProof.Test262.AsyncGen.Accepted
#print axioms JsProof.Test262.AsyncGen.World.verdict_iff
#print axioms JsProof.Test262.AsyncGen.Accepted.reported
#print axioms JsProof.Test262.AsyncGen.Program.Passes
#print axioms JsProof.Test262.AsyncGen.Program.sound
#print axioms JsProof.Test262.AsyncGen.Program.checked
#print axioms JsProof.Test262.AsyncGen.Program.refute
#print axioms JsProof.Test262.AsyncGen.Pass
#print axioms JsProof.Test262.AsyncGen.pass
#print axioms JsProof.Test262.AsyncGen.creation
#print axioms JsProof.Test262.AsyncGen.request_waiting
#print axioms JsProof.Test262.AsyncGen.World.settle_trace
#print axioms JsProof.Test262.AsyncGen.World.reply_trace
#print axioms JsProof.Test262.AsyncGen.World.requests_fifo
#print axioms JsProof.Test262.AsyncGen.World.finish_fifo
#print axioms JsProof.Test262.AsyncGen.pull_begin
#print axioms JsProof.Test262.AsyncGen.unwrap_only
#print axioms JsProof.Test262.AsyncGen.close_await
#print axioms JsProof.Test262.AsyncGen.close_restores
#print axioms JsProof.Test262.AsyncGen.failed_binding
#print axioms JsProof.Test262.AsyncGen.generator_next_done
#print axioms JsProof.Test262.AsyncGen.generator_throws
#print axioms JsProof.Test262.AsyncGen.end_no_close
#print axioms JsProof.Test262.AsyncGen.delegate_begin
#print axioms JsProof.Test262.AsyncGen.delegate_unwrap
#print axioms JsProof.Test262.AsyncGen.delegate_publish
#print axioms JsProof.Test262.AsyncGen.delegate_close_begin
#print axioms JsProof.Test262.AsyncGen.delegate_close_restores
#print axioms JsProof.Test262.AsyncGen.Accepted.stream_done
#print axioms JsProof.Test262.AsyncGen.Tests.status_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.single_status
#print axioms JsProof.Test262.AsyncGen.Tests.functionSingle_status
#print axioms JsProof.Test262.AsyncGen.Tests.empty_status
#print axioms JsProof.Test262.AsyncGen.Tests.holes_status
#print axioms JsProof.Test262.AsyncGen.Tests.nullValue_status
#print axioms JsProof.Test262.AsyncGen.Tests.nestedObject_status
#print axioms JsProof.Test262.AsyncGen.Tests.renamed_status
#print axioms JsProof.Test262.AsyncGen.Tests.outerAssigned_status
#print axioms JsProof.Test262.AsyncGen.Tests.throwsType_status
#print axioms JsProof.Test262.AsyncGen.Tests.throwsRef_status
#print axioms JsProof.Test262.AsyncGen.Tests.elisionClosed_status
#print axioms JsProof.Test262.AsyncGen.Tests.restConsumed_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongDefault_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongDefault_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.wrongCounter_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongCounter_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.wrongError_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongError_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.wrongClose_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongClose_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.wrongScope_status
#print axioms JsProof.Test262.AsyncGen.Tests.wrongScope_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.didNotReject_status
#print axioms JsProof.Test262.AsyncGen.Tests.didNotReject_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.single_trace
#print axioms JsProof.Test262.AsyncGen.Tests.function_trace
#print axioms JsProof.Test262.AsyncGen.Tests.throw_trace
#print axioms JsProof.Test262.AsyncGen.Tests.return_trace
#print axioms JsProof.Test262.AsyncGen.Tests.insufficient
#print axioms JsProof.Test262.AsyncGen.Tests.enough
#print axioms JsProof.Test262.AsyncGen.Tests.done_loop
#print axioms JsProof.Test262.AsyncGen.Tests.awaited_close
#print axioms JsProof.Test262.AsyncGen.Tests.complete_close
#print axioms JsProof.Test262.AsyncGen.Tests.queued_and_post_completion
#print axioms JsProof.Test262.AsyncGen.Tests.rejected_head_then_done
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_missingNext
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_repeatNext
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_extraParam
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_wrongFunctionKind
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_lineBeforeFn
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_lineBeforeArrow
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_commaAfterRest
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_minusRest
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_varRedeclare
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_missingAssignmentBinding
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_bindingShadow
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_harnessShadow
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_dollarShadow
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_protoOverride
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_symbolOverride
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_thenable
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_unknownAssertion
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_wrongComparison
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_wrongIncrement
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_customNext
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_loops
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_suffix
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_differentCatch
#print axioms JsProof.Test262.AsyncGen.Tests.rejects_extraToken
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_single_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_functionSingle_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_empty_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_holes_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_nullValue_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_nestedObject_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_renamed_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_outerAssigned_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_throwsType_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_throwsRef_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_elisionClosed_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_restConsumed_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongDefault_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongDefault_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongCounter_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongCounter_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongError_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongError_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongClose_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongClose_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongScope_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_wrongScope_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_didNotReject_status
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_didNotReject_refutes
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_single_trace
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_early_trace
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_exception_trace
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_insufficient
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_enough
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_no_item
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_awaited_close
#print axioms JsProof.Test262.AsyncGen.Tests.delegated_complete_close
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_newlineYield
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_notDelegated
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_emptyDelegate
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_wrongStream
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_shadowStream
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_missingNew
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_duplicate
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_awaitedElements
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_injectedAfterYield
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_noCall
#print axioms JsProof.Test262.AsyncGen.Tests.refuses_newlineInner
