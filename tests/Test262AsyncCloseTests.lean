import Test262Reflexivity
import Test262AsyncCloseFrame

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncClose.Tests
open Values


private def read (source : String) : Option Program := do
  let .ok ts := lexAll source | none
  parse ts

private def status (source : String) (n : Nat := 4) : Option Async.Verdict := do
  let p ← read source
  let t ← p.run n
  return t.verdict

private def accepted (source : String) : Bool :=
  (read source).any Program.check

theorem status_refutes {source : String} {v : Async.Verdict} {p : Program}
    (parsed : read source = some p) (observed : status source = some v)
    (bad : v ≠ .complete) : ¬ p.Passes := by
  unfold status at observed
  rw [parsed] at observed
  change (p.run 4 >>= fun t => some t.verdict) = _ at observed
  cases run : p.run 4 with
  | none => rw [run] at observed; cases observed
  | some t =>
    rw [run] at observed
    cases observed
    exact Program.refute run bad

private def absentBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    \n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}, $DONE).then($DONE, $DONE);"
theorem absentBreak_accepted : accepted absentBreak = true := by kernel_rfl

private def absentRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    \n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem absentRaised_accepted : accepted absentRaised = true := by kernel_rfl

private def nullBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: null,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}, $DONE).then($DONE, $DONE);"
theorem nullBreak_accepted : accepted nullBreak = true := by kernel_rfl

private def nullRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: null,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem nullRaised_accepted : accepted nullRaised = true := by kernel_rfl

private def undefinedBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: undefined,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}, $DONE).then($DONE, $DONE);"
theorem undefinedBreak_accepted : accepted undefinedBreak = true := by kernel_rfl

private def undefinedRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: undefined,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem undefinedRaised_accepted : accepted undefinedRaised = true := by kernel_rfl

private def symbolBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: Symbol(),\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, TypeError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem symbolBreak_accepted : accepted symbolBreak = true := by kernel_rfl

private def symbolRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: Symbol(),\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem symbolRaised_accepted : accepted symbolRaised = true := by kernel_rfl

private def boolBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: true,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, TypeError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem boolBreak_accepted : accepted boolBreak = true := by kernel_rfl

private def boolRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: true,\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem boolRaised_accepted : accepted boolRaised = true := by kernel_rfl

private def savedGetterBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem savedGetterBreak_accepted : accepted savedGetterBreak = true := by kernel_rfl

private def savedGetterRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem savedGetterRaised_accepted : accepted savedGetterRaised = true := by kernel_rfl

private def freshGetterBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw { name: \"target\" }; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Object);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem freshGetterBreak_accepted : accepted freshGetterBreak = true := by kernel_rfl

private def freshGetterRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw { name: \"target\" }; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem freshGetterRaised_accepted : accepted freshGetterRaised = true := by kernel_rfl

private def throwsBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: function() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem throwsBreak_accepted : accepted throwsBreak = true := by kernel_rfl

private def throwsRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: function() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem throwsRaised_accepted : accepted throwsRaised = true := by kernel_rfl

private def returnsBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return {}; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}, $DONE).then($DONE, $DONE);"
theorem returnsBreak_accepted : accepted returnsBreak = true := by kernel_rfl

private def returnsRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return {}; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem returnsRaised_accepted : accepted returnsRaised = true := by kernel_rfl

private def primitiveBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return true; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, TypeError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem primitiveBreak_accepted : accepted primitiveBreak = true := by kernel_rfl

private def primitiveRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return true; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem primitiveRaised_accepted : accepted primitiveRaised = true := by kernel_rfl

private def rejectsBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return Promise.reject(innerError); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem rejectsBreak_accepted : accepted rejectsBreak = true := by kernel_rfl

private def rejectsRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return Promise.reject(innerError); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem rejectsRaised_accepted : accepted rejectsRaised = true := by kernel_rfl

private def rejectsOtherBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: function() { closeCount += 1; return Promise.reject({ name: \"target\" }); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Object);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem rejectsOtherBreak_accepted : accepted rejectsOtherBreak = true := by kernel_rfl

private def rejectsOtherRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: function() { closeCount += 1; return Promise.reject({ name: \"target\" }); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem rejectsOtherRaised_accepted : accepted rejectsOtherRaised = true := by kernel_rfl

private def pendingBreak := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return new Promise(function() {}); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}, $DONE).then($DONE, $DONE);"
theorem pendingBreak_status : status pendingBreak = some .missing := by kernel_rfl
theorem pendingBreak_refutes {p : Program} (h : read pendingBreak = some p) : ¬ p.Passes :=
  status_refutes h pendingBreak_status (by intro e; cases e)

private def pendingRaised := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return new Promise(function() {}); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem pendingRaised_status : status pendingRaised = some .missing := by kernel_rfl
theorem pendingRaised_refutes {p : Program} (h : read pendingRaised = some p) : ¬ p.Passes :=
  status_refutes h pendingRaised_status (by intro e; cases e)

private def sameNameDistinct := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw { name: \"target\" }; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem sameNameDistinct_status : status sameNameDistinct = some .assertion := by kernel_rfl
theorem sameNameDistinct_refutes {p : Program} (h : read sameNameDistinct = some p) : ¬ p.Passes :=
  status_refutes h sameNameDistinct_status (by intro e; cases e)

private def innerDoesNotWin := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem innerDoesNotWin_status : status innerDoesNotWin = some .assertion := by kernel_rfl
theorem innerDoesNotWin_refutes {p : Program} (h : read innerDoesNotWin = some p) : ¬ p.Passes :=
  status_refutes h innerDoesNotWin_status (by intro e; cases e)

private def rejectionDoesNotWin := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return Promise.reject(innerError); },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem rejectionDoesNotWin_status : status rejectionDoesNotWin = some .assertion := by kernel_rfl
theorem rejectionDoesNotWin_refutes {p : Program} (h : read rejectionDoesNotWin = some p) : ¬ p.Passes :=
  status_refutes h rejectionDoesNotWin_status (by intro e; cases e)

private def wrongWrite := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return {}; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}, $DONE).then($DONE, $DONE);"
theorem wrongWrite_status : status wrongWrite = some .assertion := by kernel_rfl
theorem wrongWrite_refutes {p : Program} (h : read wrongWrite = some p) : ¬ p.Passes :=
  status_refutes h wrongWrite_status (by intro e; cases e)

private def wrongIterations := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error, innerError);\n  assert.sameValue(iterationCount, 2);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);"
theorem wrongIterations_status : status wrongIterations = some .assertion := by kernel_rfl
theorem wrongIterations_refutes {p : Program} (h : read wrongIterations = some p) : ¬ p.Passes :=
  status_refutes h wrongIterations_status (by intro e; cases e)

private def noMethod := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    \n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, TypeError);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 0);\n}).then($DONE, $DONE);"
theorem noMethod_status : status noMethod = some .failure := by kernel_rfl
theorem noMethod_refutes {p : Program} (h : read noMethod = some p) : ¬ p.Passes :=
  status_refutes h noMethod_status (by intro e; cases e)

private def badPrimitive := "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return() { closeCount += 1; return true; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    break;\n  }\n})();\npromise.then(function(value) {\n  assert.sameValue(value, undefined);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}, $DONE).then($DONE, $DONE);"
theorem badPrimitive_status : status badPrimitive = some .duplicate := by kernel_rfl
theorem badPrimitive_refutes {p : Program} (h : read badPrimitive = some p) : ¬ p.Passes :=
  status_refutes h badPrimitive_status (by intro e; cases e)

private def observe (source : String) : Option (Option Exit × Memory × List Nat) := do
  let p ← read source
  let t ← p.run 4
  return (t.result,t.h.extra,t.times)

private def getterMemory : Memory :=
  ⟨1,1,[entry 2 0,entry 3 1,entry 5 1]⟩

private def methodMemory : Memory :=
  ⟨1,1,[entry 2 0,entry 3 1,entry 6 1]⟩

theorem getter_cause : observe savedGetterBreak =
    some (some (.throwValue (.object 7)),getterMemory,[2,2,2,3]) := by kernel_rfl

theorem body_cause : observe savedGetterRaised =
    some (some (.throwValue (.object 9)),getterMemory,[2,2,2,3]) := by kernel_rfl

theorem reject_cause : observe rejectsBreak =
    some (some (.throwValue (.object 7)),methodMemory,[3,3,3,4]) := by kernel_rfl

theorem body_beats_rejected : observe rejectsRaised =
    some (some (.throwValue (.object 9)),methodMemory,[3,3,3,4]) := by kernel_rfl

theorem no_finish_before_close : observe pendingRaised =
    some (none,methodMemory,[]) := by kernel_rfl

theorem immediate_three : status savedGetterBreak 3 = some .complete := by kernel_rfl
theorem awaited_needs_more : status returnsBreak 3 = none := by kernel_rfl

theorem rejects_shadowBuiltin : (read "const Symbol = 1; const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_replaceIterator : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.iterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_differentReceiver : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\ninnerError[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_earlyReturn : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return\n{\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_earlyDone : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: true, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_customValue : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: innerError }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_duplicateReturn : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    return: null, get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_setter : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    set return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_missingBinding : (read "let closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_badGetterWrite : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 2; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_getterAfterThrow : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; closeCount += 1; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineThrow : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw\ninnerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineAsync : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async\nfunction() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_notAwait : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_wrongLoop : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of innerError) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_wrongIteration : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 2;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_silentCatch : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  \n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_uncheckedClose : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  \n}).then($DONE, $DONE);").isNone = true := by kernel_rfl

theorem rejects_replaceDone : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, undefined);").isNone = true := by kernel_rfl

theorem rejects_extraDone : (read "const innerError = { name: \"target\" };\nlet closeCount = 0;\nconst asyncIterable = {};\nasyncIterable[Symbol.asyncIterator] = function() {\n  return {\n    next: function() { return { done: false, value: null }; },\n    get return() { closeCount += 1; throw innerError; },\n  };\n};\nlet iterationCount = 0;\nconst promise = (async function() {\n  for await (const x of asyncIterable) {\n    iterationCount += 1;\n    throw new Test262Error(\"body\");\n  }\n})();\npromise.then(function(value) {\n  throw new Test262Error(\"Expected rejection, received \" + value);\n}, function(error) {\n  assert.sameValue(error.constructor, Test262Error);\n  assert.sameValue(iterationCount, 1);\n  assert.sameValue(closeCount, 1);\n}).then($DONE, $DONE); $DONE();").isNone = true := by kernel_rfl

end JsProof.Test262.AsyncClose.Tests

#print axioms JsProof.Test262.Reactions.Engine
#print axioms JsProof.Test262.Reactions.Engine.step
#print axioms JsProof.Test262.Reactions.Engine.run
#print axioms JsProof.Test262.Reactions.Runs
#print axioms JsProof.Test262.Reactions.Engine.idle
#print axioms JsProof.Test262.Reactions.Engine.next
#print axioms JsProof.Test262.Reactions.Engine.sound
#print axioms JsProof.Test262.Reactions.Runs.replay
#print axioms JsProof.Test262.Reactions.Runs.deterministic
#print axioms JsProof.Test262.Reactions.Runs.budget
#print axioms JsProof.Test262.Reactions.Runs.empty
#print axioms JsProof.Test262.Reactions.Runs.post
#print axioms JsProof.Test262.Reactions.Runs.monotone
#print axioms JsProof.Test262.Reactions.Runs.events
#print axioms JsProof.Test262.Reactions.Runs.count
#print axioms JsProof.Test262.AsyncClose.ResultValue
#print axioms JsProof.Test262.AsyncClose.Exit
#print axioms JsProof.Test262.AsyncClose.returnKey
#print axioms JsProof.Test262.AsyncClose.Step
#print axioms JsProof.Test262.AsyncClose.prefer
#print axioms JsProof.Test262.AsyncClose.Step.resume
#print axioms JsProof.Test262.AsyncClose.afterCall
#print axioms JsProof.Test262.AsyncClose.useMethod
#print axioms JsProof.Test262.AsyncClose.close
#print axioms JsProof.Test262.AsyncClose.prefer_throw
#print axioms JsProof.Test262.AsyncClose.prefer_type
#print axioms JsProof.Test262.AsyncClose.prefer_object
#print axioms JsProof.Test262.AsyncClose.prefer_nonobject
#print axioms JsProof.Test262.AsyncClose.pending
#print axioms JsProof.Test262.AsyncClose.after_get
#print axioms JsProof.Test262.AsyncClose.getter_throws
#print axioms JsProof.Test262.AsyncClose.absent
#print axioms JsProof.Test262.AsyncClose.non_callable
#print axioms JsProof.Test262.AsyncClose.method_called
#print axioms JsProof.Test262.AsyncClose.close_throw
#print axioms JsProof.Test262.AsyncClose.use_effects
#print axioms JsProof.Test262.AsyncClose.close_effects
#print axioms JsProof.Test262.AsyncClose.Reason
#print axioms JsProof.Test262.AsyncClose.Return
#print axioms JsProof.Test262.AsyncClose.Property
#print axioms JsProof.Test262.AsyncClose.Body
#print axioms JsProof.Test262.AsyncClose.Expect
#print axioms JsProof.Test262.AsyncClose.Program
#print axioms JsProof.Test262.AsyncClose.Entry
#print axioms JsProof.Test262.AsyncClose.Memory
#print axioms JsProof.Test262.AsyncClose.Store
#print axioms JsProof.Test262.AsyncClose.iteratorKey
#print axioms JsProof.Test262.AsyncClose.nextKey
#print axioms JsProof.Test262.AsyncClose.doneKey
#print axioms JsProof.Test262.AsyncClose.valueKey
#print axioms JsProof.Test262.AsyncClose.nameKey
#print axioms JsProof.Test262.AsyncClose.messageKey
#print axioms JsProof.Test262.AsyncClose.Reason.value
#print axioms JsProof.Test262.AsyncClose.Reason.name
#print axioms JsProof.Test262.AsyncClose.Property.label
#print axioms JsProof.Test262.AsyncClose.Property.descriptor
#print axioms JsProof.Test262.AsyncClose.Property.writes
#print axioms JsProof.Test262.AsyncClose.Body.exit
#print axioms JsProof.Test262.AsyncClose.iterator
#print axioms JsProof.Test262.AsyncClose.initial
#print axioms JsProof.Test262.AsyncClose.callable
#print axioms JsProof.Test262.AsyncClose.output
#print axioms JsProof.Test262.AsyncClose.record
#print axioms JsProof.Test262.AsyncClose.invoke
#print axioms JsProof.Test262.AsyncClose.get
#print axioms JsProof.Test262.AsyncClose.firstNext
#print axioms JsProof.Test262.AsyncClose.iterate
#print axioms JsProof.Test262.AsyncClose.afterNext
#print axioms JsProof.Test262.AsyncClose.bodyRun
#print axioms JsProof.Test262.AsyncClose.awaited
#print axioms JsProof.Test262.AsyncClose.asValue
#print axioms JsProof.Test262.AsyncClose.Exit.result
#print axioms JsProof.Test262.AsyncClose.encode
#print axioms JsProof.Test262.AsyncClose.decode
#print axioms JsProof.Test262.AsyncClose.conclusion
#print axioms JsProof.Test262.AsyncClose.Expect.matches
#print axioms JsProof.Test262.AsyncClose.Job
#print axioms JsProof.Test262.AsyncClose.World
#print axioms JsProof.Test262.AsyncClose.World.report
#print axioms JsProof.Test262.AsyncClose.World.check
#print axioms JsProof.Test262.AsyncClose.World.settle
#print axioms JsProof.Test262.AsyncClose.World.finish
#print axioms JsProof.Test262.AsyncClose.World.suspend
#print axioms JsProof.Test262.AsyncClose.runBody
#print axioms JsProof.Test262.AsyncClose.World.failed
#print axioms JsProof.Test262.AsyncClose.inspect
#print axioms JsProof.Test262.AsyncClose.handle
#print axioms JsProof.Test262.AsyncClose.launch
#print axioms JsProof.Test262.AsyncClose.World.pop
#print axioms JsProof.Test262.AsyncClose.engine
#print axioms JsProof.Test262.AsyncClose.step
#print axioms JsProof.Test262.AsyncClose.drain
#print axioms JsProof.Test262.AsyncClose.Program.run
#print axioms JsProof.Test262.AsyncClose.World.observed
#print axioms JsProof.Test262.AsyncClose.World.verdict
#print axioms JsProof.Test262.AsyncClose.Tokens
#print axioms JsProof.Test262.AsyncClose.Reader
#print axioms JsProof.Test262.AsyncClose.lexAll
#print axioms JsProof.Test262.AsyncClose.scanned
#print axioms JsProof.Test262.AsyncClose.property
#print axioms JsProof.Test262.AsyncClose.parse
#print axioms JsProof.Test262.AsyncClose.entry
#print axioms JsProof.Test262.AsyncClose.beforeBody
#print axioms JsProof.Test262.AsyncClose.afterBody
#print axioms JsProof.Test262.AsyncClose.after
#print axioms JsProof.Test262.AsyncClose.expectedStep
#print axioms JsProof.Test262.AsyncClose.expected
#print axioms JsProof.Test262.AsyncClose.before_body
#print axioms JsProof.Test262.AsyncClose.body_step
#print axioms JsProof.Test262.AsyncClose.next_result
#print axioms JsProof.Test262.AsyncClose.completion
#print axioms JsProof.Test262.AsyncClose.exact_effects
#print axioms JsProof.Test262.AsyncClose.state_independent_of_body
#print axioms JsProof.Test262.AsyncClose.pending_waits
#print axioms JsProof.Test262.AsyncClose.thrown_wins
#print axioms JsProof.Test262.AsyncClose.getter_effect
#print axioms JsProof.Test262.AsyncClose.method_effect
#print axioms JsProof.Test262.AsyncClose.World.outcome
#print axioms JsProof.Test262.AsyncClose.World.agrees
#print axioms JsProof.Test262.AsyncClose.Post
#print axioms JsProof.Test262.AsyncClose.agrees_iff
#print axioms JsProof.Test262.AsyncClose.Post.effects
#print axioms JsProof.Test262.AsyncClose.host_iff
#print axioms JsProof.Test262.AsyncClose.Program.check
#print axioms JsProof.Test262.AsyncClose.Program.Passes
#print axioms JsProof.Test262.AsyncClose.Program.sound
#print axioms JsProof.Test262.AsyncClose.Program.checked
#print axioms JsProof.Test262.AsyncClose.Program.refute
#print axioms JsProof.Test262.AsyncClose.Pass
#print axioms JsProof.Test262.AsyncClose.pass
#print axioms JsProof.Test262.AsyncClose.launched
#print axioms JsProof.Test262.AsyncClose.pending_subscription
#print axioms JsProof.Test262.AsyncClose.settled_subscription
#print axioms JsProof.Test262.AsyncClose.Post.no_pending
#print axioms JsProof.Test262.AsyncClose.Post.throw_preserved
#print axioms JsProof.Test262.AsyncClose.Frame
#print axioms JsProof.Test262.AsyncClose.frame
#print axioms JsProof.Test262.AsyncClose.Program.postcondition
#print axioms JsProof.Test262.AsyncClose.Program.pending_impossible
#print axioms JsProof.Test262.AsyncClose.Program.same_effects
#print axioms JsProof.Test262.AsyncClose.Tests.status_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.absentBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.absentRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.nullBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.nullRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.undefinedBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.undefinedRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.symbolBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.symbolRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.boolBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.boolRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.savedGetterBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.savedGetterRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.freshGetterBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.freshGetterRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.throwsBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.throwsRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.returnsBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.returnsRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.primitiveBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.primitiveRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.rejectsBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.rejectsRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.rejectsOtherBreak_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.rejectsOtherRaised_accepted
#print axioms JsProof.Test262.AsyncClose.Tests.pendingBreak_status
#print axioms JsProof.Test262.AsyncClose.Tests.pendingBreak_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.pendingRaised_status
#print axioms JsProof.Test262.AsyncClose.Tests.pendingRaised_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.sameNameDistinct_status
#print axioms JsProof.Test262.AsyncClose.Tests.sameNameDistinct_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.innerDoesNotWin_status
#print axioms JsProof.Test262.AsyncClose.Tests.innerDoesNotWin_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.rejectionDoesNotWin_status
#print axioms JsProof.Test262.AsyncClose.Tests.rejectionDoesNotWin_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.wrongWrite_status
#print axioms JsProof.Test262.AsyncClose.Tests.wrongWrite_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.wrongIterations_status
#print axioms JsProof.Test262.AsyncClose.Tests.wrongIterations_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.noMethod_status
#print axioms JsProof.Test262.AsyncClose.Tests.noMethod_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.badPrimitive_status
#print axioms JsProof.Test262.AsyncClose.Tests.badPrimitive_refutes
#print axioms JsProof.Test262.AsyncClose.Tests.getter_cause
#print axioms JsProof.Test262.AsyncClose.Tests.body_cause
#print axioms JsProof.Test262.AsyncClose.Tests.reject_cause
#print axioms JsProof.Test262.AsyncClose.Tests.body_beats_rejected
#print axioms JsProof.Test262.AsyncClose.Tests.no_finish_before_close
#print axioms JsProof.Test262.AsyncClose.Tests.immediate_three
#print axioms JsProof.Test262.AsyncClose.Tests.awaited_needs_more
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_shadowBuiltin
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_replaceIterator
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_differentReceiver
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_earlyReturn
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_earlyDone
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_customValue
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_duplicateReturn
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_setter
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_missingBinding
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_badGetterWrite
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_getterAfterThrow
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_newlineThrow
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_newlineAsync
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_notAwait
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_wrongLoop
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_wrongIteration
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_silentCatch
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_uncheckedClose
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_replaceDone
#print axioms JsProof.Test262.AsyncClose.Tests.rejects_extraDone
