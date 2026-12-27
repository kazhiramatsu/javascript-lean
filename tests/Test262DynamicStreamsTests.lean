import Test262DynamicStreams
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicStreams.Tests

private def modules (s fault : String) : List Modules.File :=
  [⟨"./run.js",s⟩,⟨"./a.js","export var x=2;"⟩,⟨"./b.js","export const x=5;"⟩,⟨"./f.js",fault⟩]

private def files (s : String) := modules s "throw 'oops';"
private def paths := "import('./a.js'),import('./b.js'),import('./f.js'),"
private def before := "let out=[];async function read(){for await(let item of ["
private def after := "]){out.push(item.x);}}read().then(()=>{throw 'wrong'},why=>{assert.compareArray(out,[2,5]);assert.sameValue(why,'oops');}).then($DONE,$DONE);"
private def directBody := before ++ paths ++ "import('./a.js')," ++ after

theorem appends : ∀ strict, Pass .loop strict (files directBody) := sound (by kernel_rfl)

private def yielding (name kind : String) :=
  "async function* " ++ name ++ "(){" ++ kind ++ " import('./a.js');" ++ kind ++
    " import('./b.js');" ++ kind ++ " import('./f.js');}"
private def create := "var xs=alpha();var ys=beta();async function watch(){"
private def requests := "var x=xs.next();var y=xs.next();var z=xs.next();"
private def six := requests ++ "var d=ys.next();var e=ys.next();var f=ys.next();"
private def firstCheck := "assert.sameValue((await x).value.x,2);assert.sameValue((await y).value.x,5);var reason;try{await z;}catch(err){reason=err;}assert.sameValue(reason,'oops');"
private def secondCheck := "assert.sameValue((await d).value.x,2);assert.sameValue((await e).value.x,5);reason=null;try{await f;}catch(err){reason=err;}assert.sameValue(reason,'oops');"
private def ending := "}asyncTest(watch);"
private def prefix2 := yielding "alpha" "yield" ++ yielding "beta" "yield await" ++ create ++ six
private def dualBody := prefix2 ++ firstCheck ++ secondCheck ++ ending

theorem queues : ∀ strict, Pass .paired strict (files dualBody) := sound (by kernel_rfl)
private def one := "async function* alpha(){for await(let item of [" ++ paths ++
  "]){yield item.x;}}var xs=alpha();async function watch(){" ++ requests
private def values := "assert.sameValue((await x).value,2);assert.sameValue((await y).value,5);var reason;"
private def catchZ := "try{await z;}catch(problem){reason=problem;}assert.sameValue(reason,'oops');"

theorem singleQueue : ∀ strict, Pass .generator strict (files (one ++ values ++ catchZ ++ ending)) :=
  sound (by kernel_rfl)

theorem no_tail : check .loop (files (before ++ paths ++ after)) = false := by kernel_rfl
theorem wrong_tail : check .loop
    (files (before ++ paths ++ "import('./f.js')," ++ after)) = false := by kernel_rfl
theorem thrown_newline : check .loop
    (modules directBody "throw/*\n*/'oops';") = false := by kernel_rfl
theorem no_throw : check .loop
    (modules directBody "'oops';") = false := by kernel_rfl
theorem wrong_reason : check .loop
    (modules directBody "throw 'other';") = false := by kernel_rfl
theorem shadows : check .generator
    (files (one ++ values ++
      "try{await z;}catch(reason){reason=reason;}assert.sameValue(reason,'oops');" ++ ending)) =
      false := by kernel_rfl
theorem duplicate_response : check .generator
    (files (one ++ "assert.sameValue((await x).value,2);assert.sameValue((await x).value,2);var reason;" ++
      catchZ ++ ending)) = false := by kernel_rfl
theorem swapped : check .generator
    (files (one ++ "assert.sameValue((await x).value,5);assert.sameValue((await y).value,2);var reason;" ++
      catchZ ++ ending)) = false := by kernel_rfl
theorem duplicate_done : check .paired (files (dualBody ++ "$DONE();")) = false := by kernel_rfl
theorem wrong_form : check .generator (files dualBody) = false := by kernel_rfl
theorem implicit_again : check .paired (files
    (yielding "alpha" "yield" ++ yielding "beta" "yield" ++ create ++ six ++ firstCheck ++
      secondCheck ++ ending)) = false := by kernel_rfl
theorem broken_yield : check .paired (files
    (yielding "alpha" "yield\n" ++ yielding "beta" "yield await" ++ create ++ six ++
      firstCheck ++ secondCheck ++ ending)) = false := by kernel_rfl
theorem reset_required : check .paired
    (files (prefix2 ++ firstCheck ++
      "assert.sameValue((await d).value.x,2);assert.sameValue((await e).value.x,5);" ++
      "try{await f;}catch(err){reason=err;}assert.sameValue(reason,'oops');" ++ ending)) =
    false := by kernel_rfl

end JsProof.Test262.DynamicStreams.Tests

#print axioms JsProof.Test262.DynamicStreams.rendezvous
#print axioms JsProof.Test262.DynamicStreams.Delivered
#print axioms JsProof.Test262.DynamicStreams.delivery
#print axioms JsProof.Test262.DynamicStreams.transient
#print axioms JsProof.Test262.DynamicStreams.observationally_same
#print axioms JsProof.Test262.DynamicStreams.Job
#print axioms JsProof.Test262.DynamicStreams.Engine
#print axioms JsProof.Test262.DynamicStreams.awaitResult
#print axioms JsProof.Test262.DynamicStreams.awaited
#print axioms JsProof.Test262.DynamicStreams.Paths
#print axioms JsProof.Test262.DynamicStreams.Results
#print axioms JsProof.Test262.DynamicStreams.Results.error
#print axioms JsProof.Test262.DynamicStreams.literal
#print axioms JsProof.Test262.DynamicStreams.submitted
#print axioms JsProof.Test262.DynamicStreams.exports
#print axioms JsProof.Test262.DynamicStreams.Exported
#print axioms JsProof.Test262.DynamicStreams.exported
#print axioms JsProof.Test262.DynamicStreams.parseThrow
#print axioms JsProof.Test262.DynamicStreams.throwText
#print axioms JsProof.Test262.DynamicStreams.Thrower
#print axioms JsProof.Test262.DynamicStreams.throwing
#print axioms JsProof.Test262.DynamicStreams.failure
#print axioms JsProof.Test262.DynamicStreams.poison
#print axioms JsProof.Test262.DynamicStreams.Thrown
#print axioms JsProof.Test262.DynamicStreams.thrown
#print axioms JsProof.Test262.DynamicStreams.dependencies
#print axioms JsProof.Test262.DynamicStreams.Graph
#print axioms JsProof.Test262.DynamicStreams.graph
#print axioms JsProof.Test262.DynamicStreams.Source
#print axioms JsProof.Test262.DynamicStreams.Source.path
#print axioms JsProof.Test262.DynamicStreams.Source.loaded
#print axioms JsProof.Test262.DynamicStreams.field
#print axioms JsProof.Test262.DynamicStreams.iterators
#print axioms JsProof.Test262.DynamicStreams.close
#print axioms JsProof.Test262.DynamicStreams.closed
#print axioms JsProof.Test262.DynamicStreams.Wrapped
#print axioms JsProof.Test262.DynamicStreams.unwrap
#print axioms JsProof.Test262.DynamicStreams.Pulled
#print axioms JsProof.Test262.DynamicStreams.pull
#print axioms JsProof.Test262.DynamicStreams.pull_normal
#print axioms JsProof.Test262.DynamicStreams.pull_rejected
#print axioms JsProof.Test262.DynamicStreams.Producer
#print axioms JsProof.Test262.DynamicStreams.input
#print axioms JsProof.Test262.DynamicStreams.finishYield
#print axioms JsProof.Test262.DynamicStreams.produce
#print axioms JsProof.Test262.DynamicStreams.item
#print axioms JsProof.Test262.DynamicStreams.expected
#print axioms JsProof.Test262.DynamicStreams.produced
#print axioms JsProof.Test262.DynamicStreams.Exit
#print axioms JsProof.Test262.DynamicStreams.consume
#print axioms JsProof.Test262.DynamicStreams.entry
#print axioms JsProof.Test262.DynamicStreams.pick
#print axioms JsProof.Test262.DynamicStreams.stops
#print axioms JsProof.Test262.DynamicStreams.eager
#print axioms JsProof.Test262.DynamicStreams.stopped
#print axioms JsProof.Test262.DynamicStreams.ignored
#print axioms JsProof.Test262.DynamicStreams.last_fulfilled
#print axioms JsProof.Test262.DynamicStreams.issue
#print axioms JsProof.Test262.DynamicStreams.packet
#print axioms JsProof.Test262.DynamicStreams.issued
#print axioms JsProof.Test262.DynamicStreams.Timing
#print axioms JsProof.Test262.DynamicStreams.Schedule
#print axioms JsProof.Test262.DynamicStreams.elements
#print axioms JsProof.Test262.DynamicStreams.Phase
#print axioms JsProof.Test262.DynamicStreams.Stream
#print axioms JsProof.Test262.DynamicStreams.initial
#print axioms JsProof.Test262.DynamicStreams.resume
#print axioms JsProof.Test262.DynamicStreams.submit
#print axioms JsProof.Test262.DynamicStreams.submittedThree
#print axioms JsProof.Test262.DynamicStreams.submitted_all
#print axioms JsProof.Test262.DynamicStreams.settle
#print axioms JsProof.Test262.DynamicStreams.step
#print axioms JsProof.Test262.DynamicStreams.ordered
#print axioms JsProof.Test262.DynamicStreams.firstSent
#print axioms JsProof.Test262.DynamicStreams.one
#print axioms JsProof.Test262.DynamicStreams.two
#print axioms JsProof.Test262.DynamicStreams.complete
#print axioms JsProof.Test262.DynamicStreams.after_completion
#print axioms JsProof.Test262.DynamicStreams.first
#print axioms JsProof.Test262.DynamicStreams.second
#print axioms JsProof.Test262.DynamicStreams.third
#print axioms JsProof.Test262.DynamicStreams.run
#print axioms JsProof.Test262.DynamicStreams.finished
#print axioms JsProof.Test262.DynamicStreams.observe
#print axioms JsProof.Test262.DynamicStreams.observed
#print axioms JsProof.Test262.DynamicStreams.value
#print axioms JsProof.Test262.DynamicStreams.watch
#print axioms JsProof.Test262.DynamicStreams.watched
#print axioms JsProof.Test262.DynamicStreams.checks
#print axioms JsProof.Test262.DynamicStreams.matched
#print axioms JsProof.Test262.DynamicStreams.inspect
#print axioms JsProof.Test262.DynamicStreams.inspection
#print axioms JsProof.Test262.DynamicStreams.rejectionHandler
#print axioms JsProof.Test262.DynamicStreams.handled
#print axioms JsProof.Test262.DynamicStreams.Notice
#print axioms JsProof.Test262.DynamicStreams.finish
#print axioms JsProof.Test262.DynamicStreams.direct_notice
#print axioms JsProof.Test262.DynamicStreams.helper_notice
#print axioms JsProof.Test262.DynamicStreams.failed_notice
#print axioms JsProof.Test262.DynamicStreams.Form
#print axioms JsProof.Test262.DynamicStreams.Program
#print axioms JsProof.Test262.DynamicStreams.binding
#print axioms JsProof.Test262.DynamicStreams.header
#print axioms JsProof.Test262.DynamicStreams.loop
#print axioms JsProof.Test262.DynamicStreams.checkFailure
#print axioms JsProof.Test262.DynamicStreams.direct
#print axioms JsProof.Test262.DynamicStreams.loopProducer
#print axioms JsProof.Test262.DynamicStreams.yielding
#print axioms JsProof.Test262.DynamicStreams.sequence
#print axioms JsProof.Test262.DynamicStreams.Tickets
#print axioms JsProof.Test262.DynamicStreams.Tickets.names
#print axioms JsProof.Test262.DynamicStreams.create
#print axioms JsProof.Test262.DynamicStreams.issueNext
#print axioms JsProof.Test262.DynamicStreams.requests
#print axioms JsProof.Test262.DynamicStreams.inspectValue
#print axioms JsProof.Test262.DynamicStreams.catches
#print axioms JsProof.Test262.DynamicStreams.assertions
#print axioms JsProof.Test262.DynamicStreams.asyncHelper
#print axioms JsProof.Test262.DynamicStreams.single
#print axioms JsProof.Test262.DynamicStreams.dual
#print axioms JsProof.Test262.DynamicStreams.parse
#print axioms JsProof.Test262.DynamicStreams.readSource
#print axioms JsProof.Test262.DynamicStreams.decoded
#print axioms JsProof.Test262.DynamicStreams.both
#print axioms JsProof.Test262.DynamicStreams.loopClient
#print axioms JsProof.Test262.DynamicStreams.client
#print axioms JsProof.Test262.DynamicStreams.Eager
#print axioms JsProof.Test262.DynamicStreams.eager_run
#print axioms JsProof.Test262.DynamicStreams.ProducerRun
#print axioms JsProof.Test262.DynamicStreams.generator_run
#print axioms JsProof.Test262.DynamicStreams.Clean
#print axioms JsProof.Test262.DynamicStreams.single_ok
#print axioms JsProof.Test262.DynamicStreams.paired_ok
#print axioms JsProof.Test262.DynamicStreams.compatible
#print axioms JsProof.Test262.DynamicStreams.Observed
#print axioms JsProof.Test262.DynamicStreams.all_modes
#print axioms JsProof.Test262.DynamicStreams.check
#print axioms JsProof.Test262.DynamicStreams.Completed
#print axioms JsProof.Test262.DynamicStreams.Pass
#print axioms JsProof.Test262.DynamicStreams.sound
#print axioms JsProof.Test262.DynamicStreams.Completed.reason
#print axioms JsProof.Test262.DynamicStreams.Completed.stopped
#print axioms JsProof.Test262.DynamicStreams.Completed.iterated
#print axioms JsProof.Test262.DynamicStreams.Completed.paired
#print axioms JsProof.Test262.DynamicStreams.Tests.appends
#print axioms JsProof.Test262.DynamicStreams.Tests.queues
#print axioms JsProof.Test262.DynamicStreams.Tests.singleQueue
#print axioms JsProof.Test262.DynamicStreams.Tests.no_tail
#print axioms JsProof.Test262.DynamicStreams.Tests.wrong_tail
#print axioms JsProof.Test262.DynamicStreams.Tests.thrown_newline
#print axioms JsProof.Test262.DynamicStreams.Tests.no_throw
#print axioms JsProof.Test262.DynamicStreams.Tests.wrong_reason
#print axioms JsProof.Test262.DynamicStreams.Tests.shadows
#print axioms JsProof.Test262.DynamicStreams.Tests.duplicate_response
#print axioms JsProof.Test262.DynamicStreams.Tests.swapped
#print axioms JsProof.Test262.DynamicStreams.Tests.duplicate_done
#print axioms JsProof.Test262.DynamicStreams.Tests.wrong_form
#print axioms JsProof.Test262.DynamicStreams.Tests.implicit_again
#print axioms JsProof.Test262.DynamicStreams.Tests.broken_yield
#print axioms JsProof.Test262.DynamicStreams.Tests.reset_required
