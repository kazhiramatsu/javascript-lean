import Test262DynamicCoerce
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicCoerce.Tests

private def left := "export function toString(){return '23';}"
private def right := "export function valueOf(){return 7;}"
private def files (main a b : String) : List Modules.File :=
  [⟨"./main.js",main⟩,⟨"./a.js",a⟩,⟨"./b.js",b⟩]
private def header := "async function go(){const a=await import('./a.js');const b=await import('./b.js');"
private def before := "assert.sameValue(String(a),'23');assert.sameValue(Number(a),23,'read');"
private def after := "assert.sameValue(Number(b),7);assert.sameValue(String(b),'7');"
private def footer := "}asyncTest(go);"
private def runText := header ++ before ++ after ++ footer

theorem normal : ∀ strict, Pass strict (files runText left right) := sound (by kernel_rfl)

theorem swapped_source : check (files runText right left) = false := by kernel_rfl

theorem local_only :
    check (files runText "function toString(){return '23';}" right) = false := by kernel_rfl

theorem thenable :
    check (files runText (left ++ "export function then(){}") right) = false := by kernel_rfl

theorem changed_value :
    check (files runText left "export function valueOf(){return 8;}") = false := by kernel_rfl

theorem alternate_present :
    check (files runText (left ++ right) right) = false := by kernel_rfl

theorem wrong_target : check (files
    (header ++ "assert.sameValue(String(b),'23');assert.sameValue(Number(a),23);" ++ after ++ footer)
    left right) = false := by kernel_rfl

theorem wrong_hint : check (files
    (header ++ before ++ "assert.sameValue(String(b),7);assert.sameValue(String(b),'7');" ++ footer)
    left right) = false := by kernel_rfl

theorem wrong_binding : check (files (header ++ before ++ after ++ "}asyncTest(other);")
    left right) = false := by kernel_rfl

theorem captured : check (files
    ("async function asyncTest(){const a=await import('./a.js');const b=await import('./b.js');" ++
      before ++ after ++ "}asyncTest(asyncTest);") left right) = false := by kernel_rfl

theorem duplicate : check (files (runText ++ "$DONE();") left right) = false := by kernel_rfl

theorem no_methods (m : DynamicArgument.Namespace) (hint : Objects.Conversion.Hint) :
    full ⟨m,none,none⟩ hint = some (.typeError,heap (absentTrace hint)) := by
  cases hint <;> exact absent rfl rfl

theorem number_first (m : DynamicArgument.Namespace) (s t : Slot) :
    full ⟨m,some s,some t⟩ .number = some (.normal (.primitive t.result),heap (trace .number true)) :=
  first (s := t) rfl

theorem string_first (m : DynamicArgument.Namespace) (s t : Slot) :
    full ⟨m,some s,some t⟩ .string = some (.normal (.primitive s.result),heap (trace .string true)) :=
  first (s := s) rfl

end JsProof.Test262.DynamicCoerce.Tests

#print axioms JsProof.Test262.DynamicAwaitLiteral.wait
#print axioms JsProof.Test262.DynamicAwaitLiteral.Ready
#print axioms JsProof.Test262.DynamicAwaitLiteral.start
#print axioms JsProof.Test262.DynamicAwaitLiteral.Advanced
#print axioms JsProof.Test262.DynamicAwaitLiteral.Ready.next
#print axioms JsProof.Test262.DynamicAwaitLiteral.result
#print axioms JsProof.Test262.DynamicAwaitLiteral.load
#print axioms JsProof.Test262.DynamicAwaitLiteral.Ready.object
#print axioms JsProof.Test262.DynamicCoerce.Slot
#print axioms JsProof.Test262.DynamicCoerce.Slot.method
#print axioms JsProof.Test262.DynamicCoerce.value
#print axioms JsProof.Test262.DynamicCoerce.inspect
#print axioms JsProof.Test262.DynamicCoerce.inspected
#print axioms JsProof.Test262.DynamicCoerce.accepted
#print axioms JsProof.Test262.DynamicCoerce.passive
#print axioms JsProof.Test262.DynamicCoerce.View
#print axioms JsProof.Test262.DynamicCoerce.load
#print axioms JsProof.Test262.DynamicCoerce.Loaded
#print axioms JsProof.Test262.DynamicCoerce.loaded
#print axioms JsProof.Test262.DynamicCoerce.Slot.executed
#print axioms JsProof.Test262.DynamicCoerce.Event
#print axioms JsProof.Test262.DynamicCoerce.Trace
#print axioms JsProof.Test262.DynamicCoerce.Heap
#print axioms JsProof.Test262.DynamicCoerce.heap
#print axioms JsProof.Test262.DynamicCoerce.null_prototype
#print axioms JsProof.Test262.DynamicCoerce.methodName
#print axioms JsProof.Test262.DynamicCoerce.address
#print axioms JsProof.Test262.DynamicCoerce.other
#print axioms JsProof.Test262.DynamicCoerce.View.slot
#print axioms JsProof.Test262.DynamicCoerce.property
#print axioms JsProof.Test262.DynamicCoerce.get
#print axioms JsProof.Test262.DynamicCoerce.callable
#print axioms JsProof.Test262.DynamicCoerce.call
#print axioms JsProof.Test262.DynamicCoerce.ops
#print axioms JsProof.Test262.DynamicCoerce.trace
#print axioms JsProof.Test262.DynamicCoerce.absentTrace
#print axioms JsProof.Test262.DynamicCoerce.full
#print axioms JsProof.Test262.DynamicCoerce.expected
#print axioms JsProof.Test262.DynamicCoerce.converts
#print axioms JsProof.Test262.DynamicCoerce.observed
#print axioms JsProof.Test262.DynamicCoerce.first
#print axioms JsProof.Test262.DynamicCoerce.fallback
#print axioms JsProof.Test262.DynamicCoerce.absent
#print axioms JsProof.Test262.DynamicCoerce.Loaded.method
#print axioms JsProof.Test262.DynamicCoerce.Loaded.fallback
#print axioms JsProof.Test262.DynamicCoerce.finish
#print axioms JsProof.Test262.DynamicCoerce.rendered
#print axioms JsProof.Test262.DynamicCoerce.cast
#print axioms JsProof.Test262.DynamicCoerce.Expected
#print axioms JsProof.Test262.DynamicCoerce.same
#print axioms JsProof.Test262.DynamicCoerce.same_ok
#print axioms JsProof.Test262.DynamicCoerce.pair
#print axioms JsProof.Test262.DynamicCoerce.Observed
#print axioms JsProof.Test262.DynamicCoerce.swapped
#print axioms JsProof.Test262.DynamicCoerce.checked
#print axioms JsProof.Test262.DynamicCoerce.Observed.live
#print axioms JsProof.Test262.DynamicCoerce.Program
#print axioms JsProof.Test262.DynamicCoerce.binder
#print axioms JsProof.Test262.DynamicCoerce.request
#print axioms JsProof.Test262.DynamicCoerce.coercion
#print axioms JsProof.Test262.DynamicCoerce.comparison
#print axioms JsProof.Test262.DynamicCoerce.assertions
#print axioms JsProof.Test262.DynamicCoerce.header
#print axioms JsProof.Test262.DynamicCoerce.parse
#print axioms JsProof.Test262.DynamicCoerce.script
#print axioms JsProof.Test262.DynamicCoerce.Caller
#print axioms JsProof.Test262.DynamicCoerce.both
#print axioms JsProof.Test262.DynamicCoerce.assertion
#print axioms JsProof.Test262.DynamicCoerce.acceptedValue
#print axioms JsProof.Test262.DynamicCoerce.checks
#print axioms JsProof.Test262.DynamicCoerce.logs
#print axioms JsProof.Test262.DynamicCoerce.confirms
#print axioms JsProof.Test262.DynamicCoerce.EndState
#print axioms JsProof.Test262.DynamicCoerce.client
#print axioms JsProof.Test262.DynamicCoerce.Finished
#print axioms JsProof.Test262.DynamicCoerce.finishClient
#print axioms JsProof.Test262.DynamicCoerce.Finished.responses
#print axioms JsProof.Test262.DynamicCoerce.verify
#print axioms JsProof.Test262.DynamicCoerce.check
#print axioms JsProof.Test262.DynamicCoerce.Completed
#print axioms JsProof.Test262.DynamicCoerce.verified
#print axioms JsProof.Test262.DynamicCoerce.Pass
#print axioms JsProof.Test262.DynamicCoerce.sound
#print axioms JsProof.Test262.DynamicCoerce.Completed.fallbacks
#print axioms JsProof.Test262.DynamicCoerce.Tests.normal
#print axioms JsProof.Test262.DynamicCoerce.Tests.swapped_source
#print axioms JsProof.Test262.DynamicCoerce.Tests.local_only
#print axioms JsProof.Test262.DynamicCoerce.Tests.thenable
#print axioms JsProof.Test262.DynamicCoerce.Tests.changed_value
#print axioms JsProof.Test262.DynamicCoerce.Tests.alternate_present
#print axioms JsProof.Test262.DynamicCoerce.Tests.wrong_target
#print axioms JsProof.Test262.DynamicCoerce.Tests.wrong_hint
#print axioms JsProof.Test262.DynamicCoerce.Tests.wrong_binding
#print axioms JsProof.Test262.DynamicCoerce.Tests.captured
#print axioms JsProof.Test262.DynamicCoerce.Tests.duplicate
#print axioms JsProof.Test262.DynamicCoerce.Tests.no_methods
#print axioms JsProof.Test262.DynamicCoerce.Tests.number_first
#print axioms JsProof.Test262.DynamicCoerce.Tests.string_first
