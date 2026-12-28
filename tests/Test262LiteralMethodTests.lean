import Test262LiteralMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralMethod.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem genReads :
    test ("var await=21;var fromParam,fromBody;" ++
      "class C {static {({*method(x=fromParam=await){fromBody=await;}}).method().next();}}" ++
      "assert.sameValue(fromParam,21);assert.sameValue(fromBody,21);") = true := by kernel_rfl

theorem swapped : check (.parameters true 0 2 1) = false := by kernel_rfl
theorem wrongSelf : succeeds false (.detached false false false) = false := by kernel_rfl

theorem disconnected :
    test "var obj={async method(){}} var p=obj.method(); assert(p instanceof Promise);" = false :=
  by kernel_rfl

theorem promiseBound :
    test "var obj={async method(){}}; var p=obj.method(); assert(p instanceof Promise);" = true :=
  by kernel_rfl

theorem strictYield : check (.shorthand "yield" 3 (some 3)) = false := by kernel_rfl
theorem looseYield : succeeds false (.shorthand "yield" 3 (some 3)) = true := by kernel_rfl
theorem falseExpectation : check (.staticBlock (.reference .setter 2 2 3)) = false := by kernel_rfl
theorem strictSlot : (run true (.staticBlock .arrow)).map (fun r => r.completion true) =
    some (.normal (GeneratorMeta.str "use strict")) := by kernel_rfl
theorem nonconstructible : check .construct = true := by kernel_rfl
theorem explicitReceiver : check (.parameters false 0 1 2) = true := by kernel_rfl
theorem typo :
    test "class C {static {({async method(await){}});}}" = false := by kernel_rfl
theorem wrongLine :
    test "class C {static {(()\n=>({await}));}}" = false := by kernel_rfl
theorem readsOnly :
    test "class C {static {(()=>({await}))();}}" = false := by kernel_rfl
theorem ownCall : check (.special 1 2 1 2) = true := by kernel_rfl

end JsProof.Test262.LiteralMethod.Tests

#print axioms JsProof.Test262.LiteralMethod.V
#print axioms JsProof.Test262.LiteralMethod.Tokens
#print axioms JsProof.Test262.LiteralMethod.Tag
#print axioms JsProof.Test262.LiteralMethod.lex
#print axioms JsProof.Test262.LiteralMethod.Kind
#print axioms JsProof.Test262.LiteralMethod.kind
#print axioms JsProof.Test262.LiteralMethod.Kind.key
#print axioms JsProof.Test262.LiteralMethod.StaticBody
#print axioms JsProof.Test262.LiteralMethod.Program
#print axioms JsProof.Test262.LiteralMethod.Program.looseOnly
#print axioms JsProof.Test262.LiteralMethod.Kind.staticForm
#print axioms JsProof.Test262.LiteralMethod.StaticBody.valid
#print axioms JsProof.Test262.LiteralMethod.Program.valid
#print axioms JsProof.Test262.LiteralMethod.reserved
#print axioms JsProof.Test262.LiteralMethod.Read.take
#print axioms JsProof.Test262.LiteralMethod.Read.same
#print axioms JsProof.Test262.LiteralMethod.Read.number
#print axioms JsProof.Test262.LiteralMethod.Read.text
#print axioms JsProof.Test262.LiteralMethod.Read.close
#print axioms JsProof.Test262.LiteralMethod.Read.result
#print axioms JsProof.Test262.LiteralMethod.Read.compareVar
#print axioms JsProof.Test262.LiteralMethod.Read.whole
#print axioms JsProof.Test262.LiteralMethod.Read.star
#print axioms JsProof.Test262.LiteralMethod.Read.call
#print axioms JsProof.Test262.LiteralMethod.Read.kindOf
#print axioms JsProof.Test262.LiteralMethod.Read.staticOpen
#print axioms JsProof.Test262.LiteralMethod.Read.binding
#print axioms JsProof.Test262.LiteralMethod.Read.reference
#print axioms JsProof.Test262.LiteralMethod.Read.awaitName
#print axioms JsProof.Test262.LiteralMethod.Read.shorthand
#print axioms JsProof.Test262.LiteralMethod.Read.arrowless
#print axioms JsProof.Test262.LiteralMethod.Read.detached
#print axioms JsProof.Test262.LiteralMethod.Read.fresh
#print axioms JsProof.Test262.LiteralMethod.Read.ref
#print axioms JsProof.Test262.LiteralMethod.Read.params
#print axioms JsProof.Test262.LiteralMethod.Read.construct
#print axioms JsProof.Test262.LiteralMethod.Read.yieldArgument
#print axioms JsProof.Test262.LiteralMethod.Read.promise
#print axioms JsProof.Test262.LiteralMethod.Read.object
#print axioms JsProof.Test262.LiteralMethod.Read.defaultValue
#print axioms JsProof.Test262.LiteralMethod.Read.specialBody
#print axioms JsProof.Test262.LiteralMethod.Read.specialCheck
#print axioms JsProof.Test262.LiteralMethod.Read.special
#print axioms JsProof.Test262.LiteralMethod.parse
#print axioms JsProof.Test262.LiteralMethod.globalId
#print axioms JsProof.Test262.LiteralMethod.asyncBase
#print axioms JsProof.Test262.LiteralMethod.asyncGenBase
#print axioms JsProof.Test262.LiteralMethod.asyncGenProto
#print axioms JsProof.Test262.LiteralMethod.promiseProto
#print axioms JsProof.Test262.LiteralMethod.fresh
#print axioms JsProof.Test262.LiteralMethod.baseNodes
#print axioms JsProof.Test262.LiteralMethod.Closure
#print axioms JsProof.Test262.LiteralMethod.Registry
#print axioms JsProof.Test262.LiteralMethod.retrieve
#print axioms JsProof.Test262.LiteralMethod.Kind.fields
#print axioms JsProof.Test262.LiteralMethod.Kind.title
#print axioms JsProof.Test262.LiteralMethod.Kind.parent
#print axioms JsProof.Test262.LiteralMethod.Kind.instanceBase
#print axioms JsProof.Test262.LiteralMethod.functionObject
#print axioms JsProof.Test262.LiteralMethod.put
#print axioms JsProof.Test262.LiteralMethod.Defined
#print axioms JsProof.Test262.LiteralMethod.put_iff
#print axioms JsProof.Test262.LiteralMethod.Defined.applied
#print axioms JsProof.Test262.LiteralMethod.data
#print axioms JsProof.Test262.LiteralMethod.own
#print axioms JsProof.Test262.LiteralMethod.value
#print axioms JsProof.Test262.LiteralMethod.reserve
#print axioms JsProof.Test262.LiteralMethod.install
#print axioms JsProof.Test262.LiteralMethod.install_iff
#print axioms JsProof.Test262.LiteralMethod.refer
#print axioms JsProof.Test262.LiteralMethod.registered
#print axioms JsProof.Test262.LiteralMethod.retained
#print axioms JsProof.Test262.LiteralMethod.Body
#print axioms JsProof.Test262.LiteralMethod.Frame
#print axioms JsProof.Test262.LiteralMethod.Phase
#print axioms JsProof.Test262.LiteralMethod.Memory
#print axioms JsProof.Test262.LiteralMethod.Store
#print axioms JsProof.Test262.LiteralMethod.initial
#print axioms JsProof.Test262.LiteralMethod.binding
#print axioms JsProof.Test262.LiteralMethod.read
#print axioms JsProof.Test262.LiteralMethod.save
#print axioms JsProof.Test262.LiteralMethod.record
#print axioms JsProof.Test262.LiteralMethod.saved
#print axioms JsProof.Test262.LiteralMethod.other
#print axioms JsProof.Test262.LiteralMethod.add
#print axioms JsProof.Test262.LiteralMethod.added
#print axioms JsProof.Test262.LiteralMethod.init
#print axioms JsProof.Test262.LiteralMethod.enter
#print axioms JsProof.Test262.LiteralMethod.Entered
#print axioms JsProof.Test262.LiteralMethod.enter_iff
#print axioms JsProof.Test262.LiteralMethod.detached
#print axioms JsProof.Test262.LiteralMethod.bound
#print axioms JsProof.Test262.LiteralMethod.execute
#print axioms JsProof.Test262.LiteralMethod.arguments
#print axioms JsProof.Test262.LiteralMethod.Response
#print axioms JsProof.Test262.LiteralMethod.suspend
#print axioms JsProof.Test262.LiteralMethod.invoke
#print axioms JsProof.Test262.LiteralMethod.step
#print axioms JsProof.Test262.LiteralMethod.use
#print axioms JsProof.Test262.LiteralMethod.call
#print axioms JsProof.Test262.LiteralMethod.delayed
#print axioms JsProof.Test262.LiteralMethod.requested
#print axioms JsProof.Test262.LiteralMethod.default_written
#print axioms JsProof.Test262.LiteralMethod.body_written
#print axioms JsProof.Test262.LiteralMethod.construct
#print axioms JsProof.Test262.LiteralMethod.nonconstructor
#print axioms JsProof.Test262.LiteralMethod.promiseResult
#print axioms JsProof.Test262.LiteralMethod.tested
#print axioms JsProof.Test262.LiteralMethod.settled
#print axioms JsProof.Test262.LiteralMethod.tested_iff
#print axioms JsProof.Test262.LiteralMethod.asyncEmpty
#print axioms JsProof.Test262.LiteralMethod.async_return
#print axioms JsProof.Test262.LiteralMethod.Probe
#print axioms JsProof.Test262.LiteralMethod.Probe.Holds
#print axioms JsProof.Test262.LiteralMethod.Probe.test
#print axioms JsProof.Test262.LiteralMethod.Probe.test_iff
#print axioms JsProof.Test262.LiteralMethod.matchesAll
#print axioms JsProof.Test262.LiteralMethod.every
#print axioms JsProof.Test262.LiteralMethod.Result
#print axioms JsProof.Test262.LiteralMethod.result
#print axioms JsProof.Test262.LiteralMethod.Result.completion
#print axioms JsProof.Test262.LiteralMethod.untouched
#print axioms JsProof.Test262.LiteralMethod.checked
#print axioms JsProof.Test262.LiteralMethod.once
#print axioms JsProof.Test262.LiteralMethod.installed
#print axioms JsProof.Test262.LiteralMethod.setter
#print axioms JsProof.Test262.LiteralMethod.setter_effect
#print axioms JsProof.Test262.LiteralMethod.prior
#print axioms JsProof.Test262.LiteralMethod.reference
#print axioms JsProof.Test262.LiteralMethod.initializer
#print axioms JsProof.Test262.LiteralMethod.events
#print axioms JsProof.Test262.LiteralMethod.classResult
#print axioms JsProof.Test262.LiteralMethod.block
#print axioms JsProof.Test262.LiteralMethod.exposed
#print axioms JsProof.Test262.LiteralMethod.uncalled
#print axioms JsProof.Test262.LiteralMethod.lookup_twice
#print axioms JsProof.Test262.LiteralMethod.values
#print axioms JsProof.Test262.LiteralMethod.captured
#print axioms JsProof.Test262.LiteralMethod.anonymous
#print axioms JsProof.Test262.LiteralMethod.closure
#print axioms JsProof.Test262.LiteralMethod.literal
#print axioms JsProof.Test262.LiteralMethod.shorthand
#print axioms JsProof.Test262.LiteralMethod.initialThis
#print axioms JsProof.Test262.LiteralMethod.capturedThis
#print axioms JsProof.Test262.LiteralMethod.actual
#print axioms JsProof.Test262.LiteralMethod.parameters
#print axioms JsProof.Test262.LiteralMethod.constructMethod
#print axioms JsProof.Test262.LiteralMethod.parameter
#print axioms JsProof.Test262.LiteralMethod.special
#print axioms JsProof.Test262.LiteralMethod.promise
#print axioms JsProof.Test262.LiteralMethod.evaluate
#print axioms JsProof.Test262.LiteralMethod.run
#print axioms JsProof.Test262.LiteralMethod.Runs
#print axioms JsProof.Test262.LiteralMethod.run_iff
#print axioms JsProof.Test262.LiteralMethod.succeeds
#print axioms JsProof.Test262.LiteralMethod.check
#print axioms JsProof.Test262.LiteralMethod.Effects
#print axioms JsProof.Test262.LiteralMethod.succeeds_iff
#print axioms JsProof.Test262.LiteralMethod.check_iff
#print axioms JsProof.Test262.LiteralMethod.Pass
#print axioms JsProof.Test262.LiteralMethod.pass_both
#print axioms JsProof.Test262.LiteralMethod.pass_sloppy
#print axioms JsProof.Test262.LiteralMethod.replay
#print axioms JsProof.Test262.LiteralMethod.strict_rejected
#print axioms JsProof.Test262.LiteralMethod.observed_twice
#print axioms JsProof.Test262.LiteralMethod.identity
#print axioms JsProof.Test262.LiteralMethod.receiver_answer
#print axioms JsProof.Test262.LiteralMethod.Tests.genReads
#print axioms JsProof.Test262.LiteralMethod.Tests.swapped
#print axioms JsProof.Test262.LiteralMethod.Tests.wrongSelf
#print axioms JsProof.Test262.LiteralMethod.Tests.disconnected
#print axioms JsProof.Test262.LiteralMethod.Tests.promiseBound
#print axioms JsProof.Test262.LiteralMethod.Tests.strictYield
#print axioms JsProof.Test262.LiteralMethod.Tests.looseYield
#print axioms JsProof.Test262.LiteralMethod.Tests.falseExpectation
#print axioms JsProof.Test262.LiteralMethod.Tests.strictSlot
#print axioms JsProof.Test262.LiteralMethod.Tests.nonconstructible
#print axioms JsProof.Test262.LiteralMethod.Tests.explicitReceiver
#print axioms JsProof.Test262.LiteralMethod.Tests.typo
#print axioms JsProof.Test262.LiteralMethod.Tests.wrongLine
#print axioms JsProof.Test262.LiteralMethod.Tests.readsOnly
#print axioms JsProof.Test262.LiteralMethod.Tests.ownCall
