import Test262DynamicUpdate
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicUpdate.Tests

private def files (source a b : String) : List Modules.File :=
  [⟨"./outer.js",source⟩,⟨"./a.js",a⟩,⟨"./b.js",b⟩]
private def host := "Function('return this;')()"
private def install := host ++ ".change=next=>score=next;"
private def call := "export default function(){return import('./b.js');}"
private def declaration := "export var score=4;"
private def owner := install ++ call ++ declaration
private def read := "var score=" ++ host ++ ";"
private def result := "export default 9;"
-- The consumer has a distinct binding named score. Calling change must
-- update the provider's live score and leave this alias intact.
private def consumer := read ++ "score.change(7);" ++ result
private def enter := "async function start(){const a=await import('./a.js');"
private def before := "assert.sameValue(a.score,4);"
private def during := "const b=await a.default();"
private def after := "assert.sameValue(a.score,7);assert.sameValue(b.default,9);}asyncTest(start);"
private def source := enter ++ before ++ during ++ after

theorem changes : ∀ strict, Pass strict (files source owner consumer) := sound (by kernel_rfl)

theorem shadowed : check (files source
    (host ++ ".change=score=>score=score;" ++ call ++ declaration) consumer) = false := by kernel_rfl

theorem outside_name : check (files source
    (install ++ call ++ "export var other=4;") consumer) = false := by kernel_rfl

theorem wrong_alias : check (files source owner
    (read ++ "other.change(7);" ++ result)) = false := by kernel_rfl

theorem wrong_property : check (files source owner
    (read ++ "score.elsewhere(7);" ++ result)) = false := by kernel_rfl

theorem wrong_argument : check (files source owner
    (read ++ "score.change(6);" ++ result)) = false := by kernel_rfl

theorem blocked_property : check (files source
    (host ++ ".__proto__=next=>score=next;" ++ call ++ declaration)
    (read ++ "score.__proto__(7);" ++ result)) = false := by kernel_rfl

theorem caller_collision : check (files source
    (host ++ ".start=next=>score=next;" ++ call ++ declaration)
    (read ++ "score.start(7);" ++ result)) = false := by kernel_rfl

theorem wrong_prior : check (files
    (enter ++ "assert.sameValue(a.score,7);" ++ during ++ after) owner consumer) = false :=
  by kernel_rfl

theorem wrong_order : check (files
    (enter ++ during ++ before ++ after) owner consumer) = false := by kernel_rfl

theorem newline_return : check (files source
    (install ++ "export default function(){return/*\n*/import('./b.js');}" ++ declaration)
    consumer) = false := by kernel_rfl

theorem not_called : check (files
    (enter ++ before ++ "const b=await a.default;" ++ after) owner consumer) = false := by kernel_rfl

theorem strict_this : check (files source
    (install ++ call ++ declaration)
    ("var score=Function('\"use strict\";return this;')();score.change(7);" ++ result)) = false :=
  by kernel_rfl

theorem no_observable_change : check (files
    (enter ++ before ++ during ++
      "assert.sameValue(a.score,4);assert.sameValue(b.default,9);}asyncTest(start);")
    owner (read ++ "score.change(4);" ++ result)) = false := by kernel_rfl

end JsProof.Test262.DynamicUpdate.Tests

#print axioms JsProof.Test262.DynamicUpdate.Closure
#print axioms JsProof.Test262.DynamicUpdate.Installed
#print axioms JsProof.Test262.DynamicUpdate.install
#print axioms JsProof.Test262.DynamicUpdate.Installed.find
#print axioms JsProof.Test262.DynamicUpdate.write
#print axioms JsProof.Test262.DynamicUpdate.invoke
#print axioms JsProof.Test262.DynamicUpdate.captured
#print axioms JsProof.Test262.DynamicUpdate.callback
#print axioms JsProof.Test262.DynamicUpdate.misses
#print axioms JsProof.Test262.DynamicUpdate.replace
#print axioms JsProof.Test262.DynamicUpdate.Updated
#print axioms JsProof.Test262.DynamicUpdate.changed
#print axioms JsProof.Test262.DynamicUpdate.write_const
#print axioms JsProof.Test262.DynamicUpdate.write_tdz
#print axioms JsProof.Test262.DynamicUpdate.single
#print axioms JsProof.Test262.DynamicUpdate.singleton
#print axioms JsProof.Test262.DynamicUpdate.link
#print axioms JsProof.Test262.DynamicUpdate.Linked
#print axioms JsProof.Test262.DynamicUpdate.linked
#print axioms JsProof.Test262.DynamicUpdate.read_direct
#print axioms JsProof.Test262.DynamicUpdate.observed
#print axioms JsProof.Test262.DynamicUpdate.Provider
#print axioms JsProof.Test262.DynamicUpdate.Consumer
#print axioms JsProof.Test262.DynamicUpdate.defaultKey
#print axioms JsProof.Test262.DynamicUpdate.Provider.code
#print axioms JsProof.Test262.DynamicUpdate.Consumer.code
#print axioms JsProof.Test262.DynamicUpdate.Provider.db
#print axioms JsProof.Test262.DynamicUpdate.Consumer.db
#print axioms JsProof.Test262.DynamicUpdate.Provider.address
#print axioms JsProof.Test262.DynamicUpdate.Provider.handle
#print axioms JsProof.Test262.DynamicUpdate.First
#print axioms JsProof.Test262.DynamicUpdate.assignment
#print axioms JsProof.Test262.DynamicUpdate.beginProvider
#print axioms JsProof.Test262.DynamicUpdate.Ready
#print axioms JsProof.Test262.DynamicUpdate.written
#print axioms JsProof.Test262.DynamicUpdate.begun
#print axioms JsProof.Test262.DynamicUpdate.Ready.access
#print axioms JsProof.Test262.DynamicUpdate.enter
#print axioms JsProof.Test262.DynamicUpdate.Ready.called
#print axioms JsProof.Test262.DynamicUpdate.Last
#print axioms JsProof.Test262.DynamicUpdate.declaring
#print axioms JsProof.Test262.DynamicUpdate.capture
#print axioms JsProof.Test262.DynamicUpdate.receiver
#print axioms JsProof.Test262.DynamicUpdate.consume
#print axioms JsProof.Test262.DynamicUpdate.accesses
#print axioms JsProof.Test262.DynamicUpdate.Applied
#print axioms JsProof.Test262.DynamicUpdate.applied
#print axioms JsProof.Test262.DynamicUpdate.Applied.stable
#print axioms JsProof.Test262.DynamicUpdate.Applied.distinguishes
#print axioms JsProof.Test262.DynamicUpdate.publish
#print axioms JsProof.Test262.DynamicUpdate.deferred
#print axioms JsProof.Test262.DynamicUpdate.provider
#print axioms JsProof.Test262.DynamicUpdate.consumer
#print axioms JsProof.Test262.DynamicUpdate.dependency
#print axioms JsProof.Test262.DynamicUpdate.read_source
#print axioms JsProof.Test262.DynamicUpdate.Program
#print axioms JsProof.Test262.DynamicUpdate.call
#print axioms JsProof.Test262.DynamicUpdate.parse
#print axioms JsProof.Test262.DynamicUpdate.script
#print axioms JsProof.Test262.DynamicUpdate.Parsed
#print axioms JsProof.Test262.DynamicUpdate.both
#print axioms JsProof.Test262.DynamicUpdate.request
#print axioms JsProof.Test262.DynamicUpdate.reply
#print axioms JsProof.Test262.DynamicUpdate.receives
#print axioms JsProof.Test262.DynamicUpdate.agrees
#print axioms JsProof.Test262.DynamicUpdate.Snapshot
#print axioms JsProof.Test262.DynamicUpdate.run
#print axioms JsProof.Test262.DynamicUpdate.Accepted
#print axioms JsProof.Test262.DynamicUpdate.Sequence
#print axioms JsProof.Test262.DynamicUpdate.Accepted.completed
#print axioms JsProof.Test262.DynamicUpdate.Trial
#print axioms JsProof.Test262.DynamicUpdate.evaluate
#print axioms JsProof.Test262.DynamicUpdate.check
#print axioms JsProof.Test262.DynamicUpdate.Completed
#print axioms JsProof.Test262.DynamicUpdate.completed
#print axioms JsProof.Test262.DynamicUpdate.Pass
#print axioms JsProof.Test262.DynamicUpdate.sound
#print axioms JsProof.Test262.DynamicUpdate.Completed.live
#print axioms JsProof.Test262.DynamicUpdate.Sequence.handled
#print axioms JsProof.Test262.DynamicUpdate.Tests.changes
#print axioms JsProof.Test262.DynamicUpdate.Tests.shadowed
#print axioms JsProof.Test262.DynamicUpdate.Tests.outside_name
#print axioms JsProof.Test262.DynamicUpdate.Tests.wrong_alias
#print axioms JsProof.Test262.DynamicUpdate.Tests.wrong_property
#print axioms JsProof.Test262.DynamicUpdate.Tests.wrong_argument
#print axioms JsProof.Test262.DynamicUpdate.Tests.blocked_property
#print axioms JsProof.Test262.DynamicUpdate.Tests.caller_collision
#print axioms JsProof.Test262.DynamicUpdate.Tests.wrong_prior
#print axioms JsProof.Test262.DynamicUpdate.Tests.wrong_order
#print axioms JsProof.Test262.DynamicUpdate.Tests.newline_return
#print axioms JsProof.Test262.DynamicUpdate.Tests.not_called
#print axioms JsProof.Test262.DynamicUpdate.Tests.strict_this
#print axioms JsProof.Test262.DynamicUpdate.Tests.no_observable_change
