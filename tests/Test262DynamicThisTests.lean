import Test262DynamicThis
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicThis.Tests

private def beginFn := "async function fetch(){const mod=await import(this);"
private def claims := "assert.sameValue(mod.x,'ok');assert.sameValue(mod.default,7);}"
private def call := "fetch.call('./lib.js')"
private def tail := ".then($DONE,$DONE).catch($DONE);"
private def source := beginFn ++ claims ++ call ++ tail
private def dep := "export var x='ok';export {x as forwarded} from './lib.js';export default 7;"
private def graph (s lib : String) : List Modules.File := [⟨"./start.js",s⟩,⟨"./lib.js",lib⟩]

theorem positive : ∀ strict, Pass strict (graph source dep) := sound (by kernel_rfl)
theorem broken : check (graph source "export var x='ok';export default 8;") = false := by kernel_rfl
theorem wrong_receiver : check (graph (beginFn ++ claims ++
    "fetch.call('./other.js')" ++ tail) dep) = false := by kernel_rfl

theorem bare : check (graph (beginFn ++ claims ++ "fetch('./lib.js')" ++ tail) dep) =
    false := by kernel_rfl

theorem wrong_function : check (graph (beginFn ++ claims ++
    "other.call('./lib.js')" ++ tail) dep) = false := by kernel_rfl

theorem newline : check (graph ("async/*\n*/function fetch(){const mod=await import(this);"
    ++ claims ++ call ++ tail) dep) = false := by kernel_rfl

theorem expression : check (graph ("async function fetch(){const mod=await import(this.valueOf());"
    ++ claims ++ call ++ tail) dep) = false := by kernel_rfl

theorem different_namespace : check (graph (beginFn ++
    "assert.sameValue(obj.x,'ok');assert.sameValue(mod.default,7);}" ++ call ++ tail) dep) =
    false := by kernel_rfl

theorem missing_catch : check (graph (beginFn ++ claims ++ call ++ ".then($DONE,$DONE);")
    dep) = false := by kernel_rfl

theorem extra_statement : check (graph (source ++ "$DONE();") dep) = false := by kernel_rfl

theorem then_key : check (graph source (dep ++ "export var then=1;")) = false := by kernel_rfl

theorem no_wrong_brand : stringMethod realm (.object 6) (.object 0) [] =
    some (.typeError,realm) := incompatible


end JsProof.Test262.DynamicThis.Tests

#print axioms JsProof.Test262.DynamicThis.Realm
#print axioms JsProof.Test262.DynamicThis.realm
#print axioms JsProof.Test262.DynamicThis.noGetter
#print axioms JsProof.Test262.DynamicThis.lookup
#print axioms JsProof.Test262.DynamicThis.wrap
#print axioms JsProof.Test262.DynamicThis.enter
#print axioms JsProof.Test262.DynamicThis.forward
#print axioms JsProof.Test262.DynamicThis.invoke
#print axioms JsProof.Test262.DynamicThis.thisString
#print axioms JsProof.Test262.DynamicThis.stringMethod
#print axioms JsProof.Test262.DynamicThis.ops
#print axioms JsProof.Test262.DynamicThis.specifier
#print axioms JsProof.Test262.DynamicThis.method
#print axioms JsProof.Test262.DynamicThis.bound
#print axioms JsProof.Test262.DynamicThis.strict_value
#print axioms JsProof.Test262.DynamicThis.sloppy_value
#print axioms JsProof.Test262.DynamicThis.distinct
#print axioms JsProof.Test262.DynamicThis.Projected
#print axioms JsProof.Test262.DynamicThis.converted
#print axioms JsProof.Test262.DynamicThis.unboxed
#print axioms JsProof.Test262.DynamicThis.incompatible
#print axioms JsProof.Test262.DynamicThis.Program
#print axioms JsProof.Test262.DynamicThis.enterAsync
#print axioms JsProof.Test262.DynamicThis.readClaim
#print axioms JsProof.Test262.DynamicThis.launch
#print axioms JsProof.Test262.DynamicThis.parse
#print axioms JsProof.Test262.DynamicThis.script
#print axioms JsProof.Test262.DynamicThis.Parsed
#print axioms JsProof.Test262.DynamicThis.parsed
#print axioms JsProof.Test262.DynamicThis.Request
#print axioms JsProof.Test262.DynamicThis.issue
#print axioms JsProof.Test262.DynamicThis.sent
#print axioms JsProof.Test262.DynamicThis.issued
#print axioms JsProof.Test262.DynamicThis.equivalent
#print axioms JsProof.Test262.DynamicThis.inspect
#print axioms JsProof.Test262.DynamicThis.observations
#print axioms JsProof.Test262.DynamicThis.notification
#print axioms JsProof.Test262.DynamicThis.Reply
#print axioms JsProof.Test262.DynamicThis.drive
#print axioms JsProof.Test262.DynamicThis.Lifecycle
#print axioms JsProof.Test262.DynamicThis.lifecycle
#print axioms JsProof.Test262.DynamicThis.mismatch
#print axioms JsProof.Test262.DynamicThis.Run
#print axioms JsProof.Test262.DynamicThis.execute
#print axioms JsProof.Test262.DynamicThis.passes
#print axioms JsProof.Test262.DynamicThis.check
#print axioms JsProof.Test262.DynamicThis.Ready
#print axioms JsProof.Test262.DynamicThis.Pass
#print axioms JsProof.Test262.DynamicThis.valid
#print axioms JsProof.Test262.DynamicThis.sound
#print axioms JsProof.Test262.DynamicThis.both
#print axioms JsProof.Test262.DynamicThis.Tests.positive
#print axioms JsProof.Test262.DynamicThis.Tests.broken
#print axioms JsProof.Test262.DynamicThis.Tests.wrong_receiver
#print axioms JsProof.Test262.DynamicThis.Tests.bare
#print axioms JsProof.Test262.DynamicThis.Tests.wrong_function
#print axioms JsProof.Test262.DynamicThis.Tests.newline
#print axioms JsProof.Test262.DynamicThis.Tests.expression
#print axioms JsProof.Test262.DynamicThis.Tests.different_namespace
#print axioms JsProof.Test262.DynamicThis.Tests.missing_catch
#print axioms JsProof.Test262.DynamicThis.Tests.extra_statement
#print axioms JsProof.Test262.DynamicThis.Tests.then_key
#print axioms JsProof.Test262.DynamicThis.Tests.no_wrong_brand
