import Test262Reflexivity
import Test262AsyncEvalParams
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalParams.Tests

private def verdict (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse true input <|> parse false input | return "unsupported"
  let some path := f.evaluate none | return "unsupported"
  if check .strict f || check .both f then return "wrongMode"
  if check .sloppy f then return if f.client.promise then "async" else "sync"
  if path.out.signals.length == 2 then return "double"
  return if f.client.promise then "asyncFailure" else "syncFailure"

private def src_self := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem self : verdict src_self = "async" := by kernel_rfl

private def src_prior := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var arguments='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem prior : verdict src_prior = "sync" := by kernel_rfl

private def src_following := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var arguments\"),arguments){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem following : verdict src_following = "async" := by kernel_rfl

private def src_innerEscaped := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var argu\\u006dents='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem innerEscaped : verdict src_innerEscaped = "sync" := by kernel_rfl

private def src_changedBody := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){let arguments;}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem changedBody : verdict src_changedBody = "async" := by kernel_rfl

private def src_legalVar := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var local='safe'\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem legalVar : verdict src_legalVar = "double" := by kernel_rfl

private def src_legalGenerator := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var local='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem legalGenerator : verdict src_legalGenerator = "syncFailure" := by kernel_rfl

private def src_wrongAsyncError := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof ReferenceError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem wrongAsyncError : verdict src_wrongAsyncError = "asyncFailure" := by kernel_rfl

private def src_wrongSyncError := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var arguments='value';\")){}assert.throws(TypeError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrongSyncError : verdict src_wrongSyncError = "syncFailure" := by kernel_rfl

private def src_unknownSyntax := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var if\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem unknownSyntax : verdict src_unknownSyntax = "unsupported" := by kernel_rfl

private def src_wrongPrefix := "const oldArguments=globalThis.arguments;async function f(p=eval(\"'use strict';var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem wrongPrefix : verdict src_wrongPrefix = "unsupported" := by kernel_rfl

private def src_twoStatements := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p;local=1\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem twoStatements : verdict src_twoStatements = "unsupported" := by kernel_rfl

private def src_nestedSyntax := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p + 1\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem nestedSyntax : verdict src_nestedSyntax = "unsupported" := by kernel_rfl

private def src_unknownTarget := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var external\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem unknownTarget : verdict src_unknownTarget = "unsupported" := by kernel_rfl

private def src_indirect := "const oldArguments=globalThis.arguments;async function f(p=(0,eval)(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem indirect : verdict src_indirect = "unsupported" := by kernel_rfl

private def src_evalShadow := "const oldArguments=globalThis.arguments;async function*f(eval,p=eval(\"var arguments='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem evalShadow : verdict src_evalShadow = "unsupported" := by kernel_rfl

private def src_wrongGenerator := "const oldArguments=globalThis.arguments;async function * f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem wrongGenerator : verdict src_wrongGenerator = "unsupported" := by kernel_rfl

private def src_wrongFunction := "const oldArguments=globalThis.arguments;async function f(arguments,p=eval(\"var arguments='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrongFunction : verdict src_wrongFunction = "unsupported" := by kernel_rfl

private def src_missingRead := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);}).then($DONE,$DONE);"
theorem missingRead : verdict src_missingRead = "unsupported" := by kernel_rfl

private def src_missingCallback := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);});"
theorem missingCallback : verdict src_missingCallback = "unsupported" := by kernel_rfl

private def src_wrongReceiver := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var arguments='value';\")){}assert.throws(SyntaxError,o.f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem wrongReceiver : verdict src_wrongReceiver = "unsupported" := by kernel_rfl

private def src_earlyDuplicate := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var arguments='value';\")){let arguments;}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);"
theorem earlyDuplicate : verdict src_earlyDuplicate = "unsupported" := by kernel_rfl

private def src_strictDirective := "'use strict';const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem strictDirective : verdict src_strictDirective = "unsupported" := by kernel_rfl

private def src_optionalBreak := "const oldArguments=globalThis.arguments;async\nfunction f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem optionalBreak : verdict src_optionalBreak = "unsupported" := by kernel_rfl

private def src_arrowBreak := "const oldArguments=globalThis.arguments;async function f(p=eval(\"var p\")){}f().then($DONE,error\n=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem arrowBreak : verdict src_arrowBreak = "unsupported" := by kernel_rfl

private def src_missingTerminator := "const oldArguments=globalThis.arguments;let f=async function f(p=eval(\"var p\")){}f().then($DONE,error=>{assert(error instanceof SyntaxError);assert.sameValue(globalThis.arguments,oldArguments);}).then($DONE,$DONE);"
theorem missingTerminator : verdict src_missingTerminator = "unsupported" := by kernel_rfl

private def src_extraSource := "const oldArguments=globalThis.arguments;async function*f(arguments,p=eval(\"var arguments='value';\")){}assert.throws(SyntaxError,f);assert.sameValue(globalThis.arguments,oldArguments);throw 0;"
theorem extraSource : verdict src_extraSource = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncEvalParams.Tests

#print axioms JsProof.Test262.AsyncEvalParams.Modes
#print axioms JsProof.Test262.AsyncEvalParams.Tokens
#print axioms JsProof.Test262.AsyncEvalParams.Reader
#print axioms JsProof.Test262.AsyncEvalParams.lexAll
#print axioms JsProof.Test262.AsyncEvalParams.Text
#print axioms JsProof.Test262.AsyncEvalParams.Form
#print axioms JsProof.Test262.AsyncEvalParams.Position
#print axioms JsProof.Test262.AsyncEvalParams.Body
#print axioms JsProof.Test262.AsyncEvalParams.Function
#print axioms JsProof.Test262.AsyncEvalParams.Constructor
#print axioms JsProof.Test262.AsyncEvalParams.Order
#print axioms JsProof.Test262.AsyncEvalParams.Client
#print axioms JsProof.Test262.AsyncEvalParams.Client.promise
#print axioms JsProof.Test262.AsyncEvalParams.Program
#print axioms JsProof.Test262.AsyncEvalParams.Program.fits
#print axioms JsProof.Test262.AsyncEvalParams.fits_iff
#print axioms JsProof.Test262.AsyncEvalParams.Inner.Name
#print axioms JsProof.Test262.AsyncEvalParams.Inner.Name.spelling
#print axioms JsProof.Test262.AsyncEvalParams.Inner.Declaration
#print axioms JsProof.Test262.AsyncEvalParams.Inner.name
#print axioms JsProof.Test262.AsyncEvalParams.Inner.initializer
#print axioms JsProof.Test262.AsyncEvalParams.Inner.decode
#print axioms JsProof.Test262.AsyncEvalParams.Inner.parse
#print axioms JsProof.Test262.AsyncEvalParams.Inner.Parsed
#print axioms JsProof.Test262.AsyncEvalParams.Inner.parsed
#print axioms JsProof.Test262.AsyncEvalParams.Read.mark
#print axioms JsProof.Test262.AsyncEvalParams.Read.kind
#print axioms JsProof.Test262.AsyncEvalParams.Read.parameters
#print axioms JsProof.Test262.AsyncEvalParams.Read.body
#print axioms JsProof.Test262.AsyncEvalParams.Read.terminator
#print axioms JsProof.Test262.AsyncEvalParams.Read.target
#print axioms JsProof.Test262.AsyncEvalParams.Read.error
#print axioms JsProof.Test262.AsyncEvalParams.Read.property
#print axioms JsProof.Test262.AsyncEvalParams.Read.checkError
#print axioms JsProof.Test262.AsyncEvalParams.Read.reference
#print axioms JsProof.Test262.AsyncEvalParams.Read.now
#print axioms JsProof.Test262.AsyncEvalParams.Read.checks
#print axioms JsProof.Test262.AsyncEvalParams.Read.later
#print axioms JsProof.Test262.AsyncEvalParams.parse
#print axioms JsProof.Test262.AsyncEvalParams.Slot
#print axioms JsProof.Test262.AsyncEvalParams.Frame
#print axioms JsProof.Test262.AsyncEvalParams.Position.names
#print axioms JsProof.Test262.AsyncEvalParams.Position.origin
#print axioms JsProof.Test262.AsyncEvalParams.makeArguments
#print axioms JsProof.Test262.AsyncEvalParams.reserve
#print axioms JsProof.Test262.AsyncEvalParams.install
#print axioms JsProof.Test262.AsyncEvalParams.assignSlot
#print axioms JsProof.Test262.AsyncEvalParams.lookup
#print axioms JsProof.Test262.AsyncEvalParams.Function.frame
#print axioms JsProof.Test262.AsyncEvalParams.Function.interval
#print axioms JsProof.Test262.AsyncEvalParams.origin
#print axioms JsProof.Test262.AsyncEvalParams.body_later
#print axioms JsProof.Test262.AsyncEvalParams.initialized_names
#print axioms JsProof.Test262.AsyncEvalParams.reserved_names
#print axioms JsProof.Test262.AsyncEvalParams.installed
#print axioms JsProof.Test262.AsyncEvalParams.present
#print axioms JsProof.Test262.AsyncEvalParams.instantiate
#print axioms JsProof.Test262.AsyncEvalParams.instantiated
#print axioms JsProof.Test262.AsyncEvalParams.conflict_iff
#print axioms JsProof.Test262.AsyncEvalParams.argument_conflict
#print axioms JsProof.Test262.AsyncEvalParams.parameter_conflict
#print axioms JsProof.Test262.AsyncEvalParams.fresh_name
#print axioms JsProof.Test262.AsyncEvalParams.classification
#print axioms JsProof.Test262.AsyncEvalParams.failure_before_read
#print axioms JsProof.Test262.AsyncEvalParams.Global
#print axioms JsProof.Test262.AsyncEvalParams.property
#print axioms JsProof.Test262.AsyncEvalParams.same
#print axioms JsProof.Test262.AsyncEvalParams.same_iff
#print axioms JsProof.Test262.AsyncEvalParams.unchanged
#print axioms JsProof.Test262.AsyncEvalParams.Event
#print axioms JsProof.Test262.AsyncEvalParams.Store
#print axioms JsProof.Test262.AsyncEvalParams.Store.note
#print axioms JsProof.Test262.AsyncEvalParams.Store.declare
#print axioms JsProof.Test262.AsyncEvalParams.declare_local
#print axioms JsProof.Test262.AsyncEvalParams.Function.begin
#print axioms JsProof.Test262.AsyncEvalParams.Function.eventsBefore
#print axioms JsProof.Test262.AsyncEvalParams.begin_events
#print axioms JsProof.Test262.AsyncEvalParams.Completion
#print axioms JsProof.Test262.AsyncEvalParams.Result
#print axioms JsProof.Test262.AsyncEvalParams.failAt
#print axioms JsProof.Test262.AsyncEvalParams.normalAt
#print axioms JsProof.Test262.AsyncEvalParams.Function.invoke
#print axioms JsProof.Test262.AsyncEvalParams.Function.run
#print axioms JsProof.Test262.AsyncEvalParams.no_parse
#print axioms JsProof.Test262.AsyncEvalParams.activated
#print axioms JsProof.Test262.AsyncEvalParams.blocked
#print axioms JsProof.Test262.AsyncEvalParams.failed_at_arguments
#print axioms JsProof.Test262.AsyncEvalParams.initializer_skipped
#print axioms JsProof.Test262.AsyncEvalParams.unblocked
#print axioms JsProof.Test262.AsyncEvalParams.unchanged_global
#print axioms JsProof.Test262.AsyncEvalParams.Probe
#print axioms JsProof.Test262.AsyncEvalParams.Attempt
#print axioms JsProof.Test262.AsyncEvalParams.Order.probes
#print axioms JsProof.Test262.AsyncEvalParams.examine
#print axioms JsProof.Test262.AsyncEvalParams.examined
#print axioms JsProof.Test262.AsyncEvalParams.all_probes
#print axioms JsProof.Test262.AsyncEvalParams.Route
#print axioms JsProof.Test262.AsyncEvalParams.route
#print axioms JsProof.Test262.AsyncEvalParams.Program.observe
#print axioms JsProof.Test262.AsyncEvalParams.Reaction
#print axioms JsProof.Test262.AsyncEvalParams.Job
#print axioms JsProof.Test262.AsyncEvalParams.Observation
#print axioms JsProof.Test262.AsyncEvalParams.World
#print axioms JsProof.Test262.AsyncEvalParams.syntaxObject
#print axioms JsProof.Test262.AsyncEvalParams.syntaxRejection
#print axioms JsProof.Test262.AsyncEvalParams.testError
#print axioms JsProof.Test262.AsyncEvalParams.Route.begin
#print axioms JsProof.Test262.AsyncEvalParams.Route.react
#print axioms JsProof.Test262.AsyncEvalParams.Route.accept
#print axioms JsProof.Test262.AsyncEvalParams.Route.driver
#print axioms JsProof.Test262.AsyncEvalParams.Route.cost
#print axioms JsProof.Test262.AsyncEvalParams.Route.history
#print axioms JsProof.Test262.AsyncEvalParams.Route.out
#print axioms JsProof.Test262.AsyncEvalParams.Trace
#print axioms JsProof.Test262.AsyncEvalParams.exact_trace
#print axioms JsProof.Test262.AsyncEvalParams.Route.total
#print axioms JsProof.Test262.AsyncEvalParams.Route.passed
#print axioms JsProof.Test262.AsyncEvalParams.Route.accepted
#print axioms JsProof.Test262.AsyncEvalParams.Route.check
#print axioms JsProof.Test262.AsyncEvalParams.Route.checked
#print axioms JsProof.Test262.AsyncEvalParams.Route.success
#print axioms JsProof.Test262.AsyncEvalParams.exitKind
#print axioms JsProof.Test262.AsyncEvalParams.activation_kind
#print axioms JsProof.Test262.AsyncEvalParams.entered
#print axioms JsProof.Test262.AsyncEvalParams.Program.evaluate
#print axioms JsProof.Test262.AsyncEvalParams.Program.executed
#print axioms JsProof.Test262.AsyncEvalParams.inspected
#print axioms JsProof.Test262.AsyncEvalParams.adjudicate
#print axioms JsProof.Test262.AsyncEvalParams.double_report
#print axioms JsProof.Test262.AsyncEvalParams.no_iterator_throw
#print axioms JsProof.Test262.AsyncEvalParams.Program.Positive
#print axioms JsProof.Test262.AsyncEvalParams.Program.checkAt
#print axioms JsProof.Test262.AsyncEvalParams.syntax_iff
#print axioms JsProof.Test262.AsyncEvalParams.Program.checkAt_iff
#print axioms JsProof.Test262.AsyncEvalParams.Program.Succeeds
#print axioms JsProof.Test262.AsyncEvalParams.Program.succeeds_iff
#print axioms JsProof.Test262.AsyncEvalParams.check
#print axioms JsProof.Test262.AsyncEvalParams.check_iff
#print axioms JsProof.Test262.AsyncEvalParams.recognized
#print axioms JsProof.Test262.AsyncEvalParams.Client.order
#print axioms JsProof.Test262.AsyncEvalParams.Client.path
#print axioms JsProof.Test262.AsyncEvalParams.Client.jobs
#print axioms JsProof.Test262.AsyncEvalParams.Client.reports
#print axioms JsProof.Test262.AsyncEvalParams.observed
#print axioms JsProof.Test262.AsyncEvalParams.Client.launched
#print axioms JsProof.Test262.AsyncEvalParams.Delivered
#print axioms JsProof.Test262.AsyncEvalParams.delivered
#print axioms JsProof.Test262.AsyncEvalParams.Effect
#print axioms JsProof.Test262.AsyncEvalParams.Evidence
#print axioms JsProof.Test262.AsyncEvalParams.Program.Positive.evidence
#print axioms JsProof.Test262.AsyncEvalParams.Pass
#print axioms JsProof.Test262.AsyncEvalParams.pass
#print axioms JsProof.Test262.AsyncEvalParams.Pass.checked
#print axioms JsProof.Test262.AsyncEvalParams.Pass.evidence
#print axioms JsProof.Test262.AsyncEvalParams.Tests.self
#print axioms JsProof.Test262.AsyncEvalParams.Tests.prior
#print axioms JsProof.Test262.AsyncEvalParams.Tests.following
#print axioms JsProof.Test262.AsyncEvalParams.Tests.innerEscaped
#print axioms JsProof.Test262.AsyncEvalParams.Tests.changedBody
#print axioms JsProof.Test262.AsyncEvalParams.Tests.legalVar
#print axioms JsProof.Test262.AsyncEvalParams.Tests.legalGenerator
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongAsyncError
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongSyncError
#print axioms JsProof.Test262.AsyncEvalParams.Tests.unknownSyntax
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongPrefix
#print axioms JsProof.Test262.AsyncEvalParams.Tests.twoStatements
#print axioms JsProof.Test262.AsyncEvalParams.Tests.nestedSyntax
#print axioms JsProof.Test262.AsyncEvalParams.Tests.unknownTarget
#print axioms JsProof.Test262.AsyncEvalParams.Tests.indirect
#print axioms JsProof.Test262.AsyncEvalParams.Tests.evalShadow
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongGenerator
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongFunction
#print axioms JsProof.Test262.AsyncEvalParams.Tests.missingRead
#print axioms JsProof.Test262.AsyncEvalParams.Tests.missingCallback
#print axioms JsProof.Test262.AsyncEvalParams.Tests.wrongReceiver
#print axioms JsProof.Test262.AsyncEvalParams.Tests.earlyDuplicate
#print axioms JsProof.Test262.AsyncEvalParams.Tests.strictDirective
#print axioms JsProof.Test262.AsyncEvalParams.Tests.optionalBreak
#print axioms JsProof.Test262.AsyncEvalParams.Tests.arrowBreak
#print axioms JsProof.Test262.AsyncEvalParams.Tests.missingTerminator
#print axioms JsProof.Test262.AsyncEvalParams.Tests.extraSource
