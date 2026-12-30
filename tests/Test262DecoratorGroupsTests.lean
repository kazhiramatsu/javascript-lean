import Test262DecoratorGroups
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.DecoratorGroups.Tests

open JsProof.Values


def inspect (mode : Profile) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

def outcome (s : String) := (((lex s).toOption.bind parse).bind execute)

def orderAt (s : String) := (outcome s).map fun r =>
  r.history.map fun c => (c.context,c.decorator.expr.name)

def innerLabel (s : String) := (outcome s).map fun r =>
  r.history.map fun c => c.decorator.entry.origin

def preparedCode (s : String) := ((lex s).toOption.bind parse).map fun p =>
  (p.error false false,p.error true false,p.error false true,p.error true true)

def resultField (s : String) := (outcome s).bind fun r => do
  let fn ← r.state.heap.node r.frame.outer.ctor
  let proto ← r.state.heap.node r.frame.outer.proto
  some (fn.own (key "field"),proto.own (key "field"))

example : orderAt "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field; @_ @$ static field; }" =
    some [(.methodName true,.under),(.methodName false,.under),(.methodName false,.dollar),
      (.fieldName true,.dollar),(.fieldName true,.under),(.fieldName false,.dollar)] := by kernel_rfl
example : resultField "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field; @_ @$ static field; }" =
    some (some (.data (.primitive .undef) true true true),none) := by kernel_rfl
example : orderAt "function $(){} function _(){} @($) @_ class C {}" =
    some [(.className false,.under),(.className false,.dollar)] := by kernel_rfl
example : innerLabel "class C { static #$(){} static { @C.#$ class D{} } }" =
    some [.hidden 3 .dollar] := by kernel_rfl
example : preparedCode "function yield(){} @(yield) class C {}" =
    some (true,true,false,true) := by kernel_rfl
example : preparedCode "let ns={yield(){},};@ns.yield class C {}" =
    some (false,false,false,false) := by kernel_rfl
example : preparedCode "function yield(){} class C {@yield method(){} @yield static method(){} @yield field; @yield static field;}" =
    some (true,true,true,true) := by kernel_rfl

example : inspect .group "function $(){} function o(){} @o @$ @o class C {}" = some true := by kernel_rfl
example : inspect .yieldCase "function yield(){} var C = @(yield) class {};" = some true := by kernel_rfl
example : inspect .element "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field; @_ @$ static field; }" = some true := by kernel_rfl
example : inspect .nested "class C { static #yield(){} static #await(){} static { @C.#yield @C.#await class D {} } }" = some true := by kernel_rfl
example : inspect .accessor "class C { accessor $; accessor \\u2118; accessor ZW_\\u200C_NJ; }" = some true := by kernel_rfl
example : inspect .group "function decorator(){return () => {};} var $ = decorator; var C = @$() @$() class {};" = some true := by kernel_rfl
example : inspect .group "function \\u{6F}(){} @o @(o) class C {}" = some true := by kernel_rfl
example : inspect .group "function await(){} var C=@(await) class {};" = some true := by kernel_rfl
example : inspect .group "let ns = {yield(){}, await(){},};@ns.yield @ns.await class C {}" = some true := by kernel_rfl
example : inspect .yieldCase "function decorator(){return () => {};} var yield = decorator; @yield() class C {}" = some true := by kernel_rfl
example : inspect .yieldCase "function yield(){} @yield class C {}" = some true := by kernel_rfl
example : inspect .nested "class C { static #o(){} static{var D=@C.#\\u{6F} class {}}};" = some true := by kernel_rfl
example : inspect .accessor "var C=class { accessor await; accessor yield; };" = some true := by kernel_rfl
example : inspect .group "function yield(){} var C = @(yield) class {};" = some false := by kernel_rfl
example : inspect .yieldCase "function $(){} function o(){} @o @$ @o class C {}" = some false := by kernel_rfl
example : inspect .nested "class C { accessor $; accessor \\u2118; accessor ZW_\\u200C_NJ; }" = some false := by kernel_rfl
example : inspect .group "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field; @_ @$ static field; }" = some false := by kernel_rfl
example : inspect .element "class C { static #yield(){} static #await(){} static { @C.#yield @C.#await class D {} } }" = some false := by kernel_rfl
example : inspect .accessor "function $(){} function o(){} @o @$ @o class C {}" = some false := by kernel_rfl
example : inspect .group "function $(){} @_ class C {}" = some false := by kernel_rfl
example : inspect .group "function $(){} @$() class C {}" = some false := by kernel_rfl
example : inspect .group "function decorator(){return () => {};} var $ = decorator; @$ class C {}" = some false := by kernel_rfl
example : inspect .group "let ns = {$(){},};@ns._ class C {}" = some false := by kernel_rfl
example : inspect .group "let ns = {$(){},};@$ class C {}" = some false := by kernel_rfl
example : inspect .nested "class C { static #o(){} static { @C.#$ class D{} } }" = some false := by kernel_rfl
example : inspect .yieldCase "function yield(){} @$ class C {}" = some false := by kernel_rfl
example : inspect .element "function yield(){} function _(){} class C { @yield @_ method(){} @_ static method(){} @yield field; @_ @yield static field; }" = some false := by kernel_rfl
example : inspect .group "function $(){return 1;} @$ class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @($ class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @$ class C {} throw 0" = none := by kernel_rfl
example : inspect .group "function $(){} @\\u{6F}x class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @\\u2118\\u2118 class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @\\u{6F class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @zw_\\u200D_J class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @/*" = none := by kernel_rfl
example : inspect .group "function $(){} @$()() class C {}" = none := by kernel_rfl
example : inspect .group "function $(){} @ns[$] class C {}" = none := by kernel_rfl
example : inspect .group "function decorator(){return\n() => {};} var $=decorator; @$() class C {}" = none := by kernel_rfl
example : inspect .group "function decorator(){return ()/*\n*/=> {};} var $=decorator; @$() class C {}" = none := by kernel_rfl
example : inspect .group "let ns={ $(){}, } @ns.$ class C {}" = none := by kernel_rfl
example : inspect .group "function o(){} function \\u{6F}(){} @o class C {}" = none := by kernel_rfl
example : inspect .accessor "class C { accessor\n$; }" = none := by kernel_rfl
example : inspect .accessor "class C { accessor /*\r*/ _; }" = none := by kernel_rfl
example : inspect .accessor "class C { accessor o; accessor \\u{6F}; }" = none := by kernel_rfl
example : inspect .accessor "class C { accessor $ = 1; }" = none := by kernel_rfl
example : inspect .nested "class C { static # yield(){} static #await(){} static { @C.#yield @C.#await class D {} } }" = none := by kernel_rfl
example : inspect .nested "class C { static #yield(){} static #await(){} static { @C.#yield @C.# await class D {} } }" = none := by kernel_rfl
example : inspect .nested "class C { static #yield(){} static #yield(){} static { @C.#yield @C.#await class D {} } }" = none := by kernel_rfl
example : inspect .nested "class C { static #yield(){} static #await(){} static { @C.#yield @C.#await class C {} } }" = none := by kernel_rfl
example : inspect .nested "class C { static #yield(){} static #await(){} static { @D.#yield @C.#await class D {} } }" = none := by kernel_rfl
example : inspect .element "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field; @_ @$ field; }" = none := by kernel_rfl
example : inspect .element "function $(){} function _(){} class C { @$ @_ method(){} @_ static method(){} @$ field(){} @_ @$ static field; }" = none := by kernel_rfl

end JsProof.Test262.DecoratorGroups.Tests

#print axioms JsProof.Test262.DecoratorGroups.Scanner.identifier
#print axioms JsProof.Test262.DecoratorGroups.Scanner.boundary
#print axioms JsProof.Test262.DecoratorGroups.Scanner.word
#print axioms JsProof.Test262.DecoratorGroups.Scanner.read
#print axioms JsProof.Test262.DecoratorGroups.Scanner.Scanned
#print axioms JsProof.Test262.DecoratorGroups.Scanner.adjacent
#print axioms JsProof.Test262.DecoratorGroups.lex
#print axioms JsProof.Test262.DecoratorGroups.lexed_body
#print axioms JsProof.Test262.DecoratorGroups.Label
#print axioms JsProof.Test262.DecoratorGroups.Label.spell
#print axioms JsProof.Test262.DecoratorGroups.Label.units
#print axioms JsProof.Test262.DecoratorGroups.Label.read
#print axioms JsProof.Test262.DecoratorGroups.Label.readPrivate
#print axioms JsProof.Test262.DecoratorGroups.Label.roundtrip
#print axioms JsProof.Test262.DecoratorGroups.Label.injective
#print axioms JsProof.Test262.DecoratorGroups.Form
#print axioms JsProof.Test262.DecoratorGroups.Expr
#print axioms JsProof.Test262.DecoratorGroups.ListAt
#print axioms JsProof.Test262.DecoratorGroups.Scope
#print axioms JsProof.Test262.DecoratorGroups.Prelude
#print axioms JsProof.Test262.DecoratorGroups.Program
#print axioms JsProof.Test262.DecoratorGroups.Profile
#print axioms JsProof.Test262.DecoratorGroups.Expr.yieldRef
#print axioms JsProof.Test262.DecoratorGroups.refs
#print axioms JsProof.Test262.DecoratorGroups.Prelude.yieldBinding
#print axioms JsProof.Test262.DecoratorGroups.Program.outer
#print axioms JsProof.Test262.DecoratorGroups.Program.profile
#print axioms JsProof.Test262.DecoratorGroups.Program.error
#print axioms JsProof.Test262.DecoratorGroups.strict_reference
#print axioms JsProof.Test262.DecoratorGroups.exempt_outer
#print axioms JsProof.Test262.DecoratorGroups.property_names
#print axioms JsProof.Test262.DecoratorGroups.Decode.Input
#print axioms JsProof.Test262.DecoratorGroups.Decode.many
#print axioms JsProof.Test262.DecoratorGroups.Decode.someList
#print axioms JsProof.Test262.DecoratorGroups.Decode.unique
#print axioms JsProof.Test262.DecoratorGroups.Decode.names
#print axioms JsProof.Test262.DecoratorGroups.Decode.alias
#print axioms JsProof.Test262.DecoratorGroups.Decode.hoisted
#print axioms JsProof.Test262.DecoratorGroups.Decode.concise
#print axioms JsProof.Test262.DecoratorGroups.Decode.hiddenMethod
#print axioms JsProof.Test262.DecoratorGroups.Decode.autoField
#print axioms JsProof.Test262.DecoratorGroups.Decode.terminator
#print axioms JsProof.Test262.DecoratorGroups.Decode.setup
#print axioms JsProof.Test262.DecoratorGroups.Decode.expression
#print axioms JsProof.Test262.DecoratorGroups.Decode.marker
#print axioms JsProof.Test262.DecoratorGroups.Decode.decorators
#print axioms JsProof.Test262.DecoratorGroups.Decode.elements
#print axioms JsProof.Test262.DecoratorGroups.Decode.outer
#print axioms JsProof.Test262.DecoratorGroups.Decode.block
#print axioms JsProof.Test262.DecoratorGroups.Decode.accessors
#print axioms JsProof.Test262.DecoratorGroups.parse
#print axioms JsProof.Test262.DecoratorGroups.key
#print axioms JsProof.Test262.DecoratorGroups.num
#print axioms JsProof.Test262.DecoratorGroups.hidden
#print axioms JsProof.Test262.DecoratorGroups.link
#print axioms JsProof.Test262.DecoratorGroups.functionObject
#print axioms JsProof.Test262.DecoratorGroups.ordinaryPrototype
#print axioms JsProof.Test262.DecoratorGroups.initial
#print axioms JsProof.Test262.DecoratorGroups.Code
#print axioms JsProof.Test262.DecoratorGroups.World
#print axioms JsProof.Test262.DecoratorGroups.World.code
#print axioms JsProof.Test262.DecoratorGroups.World.bound
#print axioms JsProof.Test262.DecoratorGroups.empty
#print axioms JsProof.Test262.DecoratorGroups.World.allocate
#print axioms JsProof.Test262.DecoratorGroups.World.create
#print axioms JsProof.Test262.DecoratorGroups.lookup_created
#print axioms JsProof.Test262.DecoratorGroups.fresh_created
#print axioms JsProof.Test262.DecoratorGroups.World.install
#print axioms JsProof.Test262.DecoratorGroups.installed
#print axioms JsProof.Test262.DecoratorGroups.makeFunction
#print axioms JsProof.Test262.DecoratorGroups.World.bindName
#print axioms JsProof.Test262.DecoratorGroups.declare
#print axioms JsProof.Test262.DecoratorGroups.aliasAll
#print axioms JsProof.Test262.DecoratorGroups.putMethods
#print axioms JsProof.Test262.DecoratorGroups.beginScript
#print axioms JsProof.Test262.DecoratorGroups.Class
#print axioms JsProof.Test262.DecoratorGroups.newClass
#print axioms JsProof.Test262.DecoratorGroups.class_ids
#print axioms JsProof.Test262.DecoratorGroups.address
#print axioms JsProof.Test262.DecoratorGroups.capturePrivate
#print axioms JsProof.Test262.DecoratorGroups.installPrivate
#print axioms JsProof.Test262.DecoratorGroups.preparePrivate
#print axioms JsProof.Test262.DecoratorGroups.privateGet
#print axioms JsProof.Test262.DecoratorGroups.privateGet_iff
#print axioms JsProof.Test262.DecoratorGroups.private_ready
#print axioms JsProof.Test262.DecoratorGroups.wrong_object
#print axioms JsProof.Test262.DecoratorGroups.wrong_owner
#print axioms JsProof.Test262.DecoratorGroups.prototype_irrelevant
#print axioms JsProof.Test262.DecoratorGroups.Accessor
#print axioms JsProof.Test262.DecoratorGroups.Accessor.address
#print axioms JsProof.Test262.DecoratorGroups.Accessor.descriptor
#print axioms JsProof.Test262.DecoratorGroups.Accessor.define
#print axioms JsProof.Test262.DecoratorGroups.autoOne
#print axioms JsProof.Test262.DecoratorGroups.captureAuto
#print axioms JsProof.Test262.DecoratorGroups.defineAuto
#print axioms JsProof.Test262.DecoratorGroups.auto_functions
#print axioms JsProof.Test262.DecoratorGroups.captured_auto
#print axioms JsProof.Test262.DecoratorGroups.defined_auto
#print axioms JsProof.Test262.DecoratorGroups.initializeBacking
#print axioms JsProof.Test262.DecoratorGroups.noCallback
#print axioms JsProof.Test262.DecoratorGroups.readAuto
#print axioms JsProof.Test262.DecoratorGroups.writeAuto
#print axioms JsProof.Test262.DecoratorGroups.deferred
#print axioms JsProof.Test262.DecoratorGroups.Origin
#print axioms JsProof.Test262.DecoratorGroups.Entry
#print axioms JsProof.Test262.DecoratorGroups.Saved
#print axioms JsProof.Test262.DecoratorGroups.absent
#print axioms JsProof.Test262.DecoratorGroups.memberRead
#print axioms JsProof.Test262.DecoratorGroups.member_read
#print axioms JsProof.Test262.DecoratorGroups.resolve
#print axioms JsProof.Test262.DecoratorGroups.parenthesized
#print axioms JsProof.Test262.DecoratorGroups.static_callback
#print axioms JsProof.Test262.DecoratorGroups.new_arrow
#print axioms JsProof.Test262.DecoratorGroups.evaluate
#print axioms JsProof.Test262.DecoratorGroups.Evaluated
#print axioms JsProof.Test262.DecoratorGroups.Evaluated.run
#print axioms JsProof.Test262.DecoratorGroups.evaluate_iff
#print axioms JsProof.Test262.DecoratorGroups.Evaluated.order
#print axioms JsProof.Test262.DecoratorGroups.Target
#print axioms JsProof.Test262.DecoratorGroups.Target.argument
#print axioms JsProof.Test262.DecoratorGroups.Context
#print axioms JsProof.Test262.DecoratorGroups.Target.context
#print axioms JsProof.Test262.DecoratorGroups.Call
#print axioms JsProof.Test262.DecoratorGroups.invoke
#print axioms JsProof.Test262.DecoratorGroups.returnsUndefined
#print axioms JsProof.Test262.DecoratorGroups.dispatch
#print axioms JsProof.Test262.DecoratorGroups.Called
#print axioms JsProof.Test262.DecoratorGroups.Called.run
#print axioms JsProof.Test262.DecoratorGroups.dispatch_iff
#print axioms JsProof.Test262.DecoratorGroups.Called.trace
#print axioms JsProof.Test262.DecoratorGroups.applyList
#print axioms JsProof.Test262.DecoratorGroups.expressionOf
#print axioms JsProof.Test262.DecoratorGroups.order
#print axioms JsProof.Test262.DecoratorGroups.no_new_initializer
#print axioms JsProof.Test262.DecoratorGroups.Batch
#print axioms JsProof.Test262.DecoratorGroups.Batch.calls
#print axioms JsProof.Test262.DecoratorGroups.installTarget
#print axioms JsProof.Test262.DecoratorGroups.process
#print axioms JsProof.Test262.DecoratorGroups.Processed
#print axioms JsProof.Test262.DecoratorGroups.Processed.run
#print axioms JsProof.Test262.DecoratorGroups.process_iff
#print axioms JsProof.Test262.DecoratorGroups.logFor
#print axioms JsProof.Test262.DecoratorGroups.Processed.trace
#print axioms JsProof.Test262.DecoratorGroups.method_step
#print axioms JsProof.Test262.DecoratorGroups.Deferred
#print axioms JsProof.Test262.DecoratorGroups.Frame
#print axioms JsProof.Test262.DecoratorGroups.classFrame
#print axioms JsProof.Test262.DecoratorGroups.localFrame
#print axioms JsProof.Test262.DecoratorGroups.methods
#print axioms JsProof.Test262.DecoratorGroups.autoFrame
#print axioms JsProof.Test262.DecoratorGroups.methodObject
#print axioms JsProof.Test262.DecoratorGroups.prepareElements
#print axioms JsProof.Test262.DecoratorGroups.prepare
#print axioms JsProof.Test262.DecoratorGroups.Prepared
#print axioms JsProof.Test262.DecoratorGroups.bind_some
#print axioms JsProof.Test262.DecoratorGroups.Prepared.run
#print axioms JsProof.Test262.DecoratorGroups.prepare_iff
#print axioms JsProof.Test262.DecoratorGroups.Program.applications
#print axioms JsProof.Test262.DecoratorGroups.labels_of_log
#print axioms JsProof.Test262.DecoratorGroups.last_log
#print axioms JsProof.Test262.DecoratorGroups.Prepared.sequence
#print axioms JsProof.Test262.DecoratorGroups.leave
#print axioms JsProof.Test262.DecoratorGroups.finish
#print axioms JsProof.Test262.DecoratorGroups.static_defined
#print axioms JsProof.Test262.DecoratorGroups.leaves_private
#print axioms JsProof.Test262.DecoratorGroups.ResultState
#print axioms JsProof.Test262.DecoratorGroups.ResultState.globalC
#print axioms JsProof.Test262.DecoratorGroups.ScriptValue
#print axioms JsProof.Test262.DecoratorGroups.execute
#print axioms JsProof.Test262.DecoratorGroups.Executed
#print axioms JsProof.Test262.DecoratorGroups.execute_iff
#print axioms JsProof.Test262.DecoratorGroups.Executed.trace
#print axioms JsProof.Test262.DecoratorGroups.Executed.unique
#print axioms JsProof.Test262.DecoratorGroups.Completion
#print axioms JsProof.Test262.DecoratorGroups.scriptRun
#print axioms JsProof.Test262.DecoratorGroups.script_ok
#print axioms JsProof.Test262.DecoratorGroups.early
#print axioms JsProof.Test262.DecoratorGroups.read_pure
#print axioms JsProof.Test262.DecoratorGroups.member_state
#print axioms JsProof.Test262.DecoratorGroups.Profile.diagnostic
#print axioms JsProof.Test262.DecoratorGroups.gate
#print axioms JsProof.Test262.DecoratorGroups.approved
#print axioms JsProof.Test262.DecoratorGroups.Runs
#print axioms JsProof.Test262.DecoratorGroups.approved_iff
#print axioms JsProof.Test262.DecoratorGroups.Runs.normal
#print axioms JsProof.Test262.DecoratorGroups.Runs.diagnosis
#print axioms JsProof.Test262.DecoratorGroups.Pass
#print axioms JsProof.Test262.DecoratorGroups.verified
#print axioms JsProof.Test262.DecoratorGroups.Pass.replay
#print axioms JsProof.Test262.DecoratorGroups.Pass.normal
#print axioms JsProof.Test262.DecoratorGroups.Pass.diagnosis
