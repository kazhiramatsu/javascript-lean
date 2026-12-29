import Test262ReferencePrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ReferencePrimitive.Tests


def trial (remote : Bool) : Program := ⟨remote,true,families.map fun f => ⟨f,.write 1 []⟩⟩

theorem intercepted : check true (trial true) = true := by kernel_rfl

def reading : Program := ⟨true,false,families.map fun f => ⟨f,.read [117,48] [117,48]⟩⟩

theorem viaOther : check true reading = true := by kernel_rfl

theorem mismatchedRealm : check false reading = false := by kernel_rfl

theorem wrongCounter :
    assign true .number 2 (initial true) = none := by kernel_rfl

theorem differentExpected :
    read false .boolean [97] [98] (initial false) = none := by kernel_rfl

theorem differentHome :
    (realm true).wrapperPrototype (Family.base false true .symbol) ≠
      (realm false).wrapperPrototype (Family.base false true .symbol) := by decide

theorem strictAssignment :
    Objects.PrimitivePut.put true (realm false) hooks inert (initial true)
      (Family.base true false .number) targetKey rhs 3 =
      some (.typeError,((initial true).allocate {prototype := some (proto false .number)}).2 |> fun h =>
        {h with extra := {h.extra with boxes := [(13,Family.base true false .number)]}}) := by kernel_rfl

theorem insufficient : Objects.PrimitivePut.store (realm true) hooks inert (initial true)
    (Family.base true true .number) targetKey rhs 2 = none := by kernel_rfl

theorem strictDirect : referenceStrict true false = true := rfl

theorem sloppyIndirect : referenceStrict true true = false := rfl

def row (remote : Bool) (x : String) :=
  match lex x with
  | .error _ => none
  | .ok t => Read.write remote .number t

def capture (text : String) := "spy=new Proxy({},{set:function(){numberCount+=1;return true;}});" ++
  "Object.setPrototypeOf(other.Number.prototype,spy);other.eval('" ++ text ++
  "');assert.sameValue(numberCount,1,'n');"

theorem matching :
    row true (capture "0..test262 = null;") =
      some (⟨.number,.write 1 [110]⟩,[]) := by kernel_rfl

theorem extraSource :
    row true (capture "0..test262 = null;evil()") = none := by kernel_rfl

theorem otherKind :
    row true (capture "true.test262 = null;") = none := by kernel_rfl

theorem missingDot :
    row true (capture "0.test262 = null;") = none := by kernel_rfl


end JsProof.Test262.ReferencePrimitive.Tests

#print axioms JsProof.Objects.PrimitivePut.trap
#print axioms JsProof.Objects.PrimitivePut.walk
#print axioms JsProof.Objects.PrimitivePut.Walk
#print axioms JsProof.Objects.PrimitivePut.Walk.runs
#print axioms JsProof.Objects.PrimitivePut.walk_iff
#print axioms JsProof.Objects.PrimitivePut.Walk.unique
#print axioms JsProof.Objects.PrimitivePut.Walk.increase
#print axioms JsProof.Objects.PrimitivePut.store
#print axioms JsProof.Objects.PrimitivePut.Stored
#print axioms JsProof.Objects.PrimitivePut.store_iff
#print axioms JsProof.Objects.PrimitivePut.put
#print axioms JsProof.Objects.PrimitivePut.put_iff
#print axioms JsProof.Objects.PrimitivePut.Stored.increase
#print axioms JsProof.Objects.PrimitivePut.Stored.abrupt
#print axioms JsProof.Objects.PrimitivePut.Stored.refused
#print axioms JsProof.Objects.PrimitivePut.Stored.accepted
#print axioms JsProof.Objects.PrimitivePut.trapped
#print axioms JsProof.Objects.PrimitivePut.trapThrow
#print axioms JsProof.Objects.PrimitivePut.forwarded
#print axioms JsProof.Test262.ReferencePrimitive.Family
#print axioms JsProof.Test262.ReferencePrimitive.families
#print axioms JsProof.Test262.ReferencePrimitive.Family.index
#print axioms JsProof.Test262.ReferencePrimitive.Family.name
#print axioms JsProof.Test262.ReferencePrimitive.Family.counter
#print axioms JsProof.Test262.ReferencePrimitive.Family.base
#print axioms JsProof.Test262.ReferencePrimitive.Family.ofValue
#print axioms JsProof.Test262.ReferencePrimitive.root
#print axioms JsProof.Test262.ReferencePrimitive.proto
#print axioms JsProof.Test262.ReferencePrimitive.globalId
#print axioms JsProof.Test262.ReferencePrimitive.targetKey
#print axioms JsProof.Test262.ReferencePrimitive.rhs
#print axioms JsProof.Test262.ReferencePrimitive.Register
#print axioms JsProof.Test262.ReferencePrimitive.Event
#print axioms JsProof.Test262.ReferencePrimitive.Memory
#print axioms JsProof.Test262.ReferencePrimitive.Heap
#print axioms JsProof.Test262.ReferencePrimitive.inert
#print axioms JsProof.Test262.ReferencePrimitive.realm
#print axioms JsProof.Test262.ReferencePrimitive.plain
#print axioms JsProof.Test262.ReferencePrimitive.global
#print axioms JsProof.Test262.ReferencePrimitive.initial
#print axioms JsProof.Test262.ReferencePrimitive.ops
#print axioms JsProof.Test262.ReferencePrimitive.distinct
#print axioms JsProof.Test262.ReferencePrimitive.baseFamily
#print axioms JsProof.Test262.ReferencePrimitive.fresh
#print axioms JsProof.Test262.ReferencePrimitive.receiver
#print axioms JsProof.Test262.ReferencePrimitive.count
#print axioms JsProof.Test262.ReferencePrimitive.register
#print axioms JsProof.Test262.ReferencePrimitive.handlerNode
#print axioms JsProof.Test262.ReferencePrimitive.allocate
#print axioms JsProof.Test262.ReferencePrimitive.byProxy
#print axioms JsProof.Test262.ReferencePrimitive.link
#print axioms JsProof.Test262.ReferencePrimitive.lookup
#print axioms JsProof.Test262.ReferencePrimitive.choose
#print axioms JsProof.Test262.ReferencePrimitive.bump
#print axioms JsProof.Test262.ReferencePrimitive.write
#print axioms JsProof.Test262.ReferencePrimitive.hooks
#print axioms JsProof.Test262.ReferencePrimitive.install
#print axioms JsProof.Test262.ReferencePrimitive.installed
#print axioms JsProof.Test262.ReferencePrimitive.more
#print axioms JsProof.Test262.ReferencePrimitive.Operation
#print axioms JsProof.Test262.ReferencePrimitive.Step
#print axioms JsProof.Test262.ReferencePrimitive.Program
#print axioms JsProof.Test262.ReferencePrimitive.value
#print axioms JsProof.Test262.ReferencePrimitive.read
#print axioms JsProof.Test262.ReferencePrimitive.observed
#print axioms JsProof.Test262.ReferencePrimitive.intercept
#print axioms JsProof.Test262.ReferencePrimitive.assign
#print axioms JsProof.Test262.ReferencePrimitive.step
#print axioms JsProof.Test262.ReferencePrimitive.steps
#print axioms JsProof.Test262.ReferencePrimitive.run
#print axioms JsProof.Test262.ReferencePrimitive.check
#print axioms JsProof.Test262.ReferencePrimitive.referenceStrict
#print axioms JsProof.Test262.ReferencePrimitive.Fetched
#print axioms JsProof.Test262.ReferencePrimitive.read_iff
#print axioms JsProof.Test262.ReferencePrimitive.Fetched.wrapper
#print axioms JsProof.Test262.ReferencePrimitive.Assigned
#print axioms JsProof.Test262.ReferencePrimitive.assign_iff
#print axioms JsProof.Test262.ReferencePrimitive.Assigned.effective
#print axioms JsProof.Test262.ReferencePrimitive.Action
#print axioms JsProof.Test262.ReferencePrimitive.Trace
#print axioms JsProof.Test262.ReferencePrimitive.step_iff
#print axioms JsProof.Test262.ReferencePrimitive.steps_iff
#print axioms JsProof.Test262.ReferencePrimitive.Trace.unique
#print axioms JsProof.Test262.ReferencePrimitive.trail
#print axioms JsProof.Test262.ReferencePrimitive.Trace.order
#print axioms JsProof.Test262.ReferencePrimitive.Trace.calls
#print axioms JsProof.Test262.ReferencePrimitive.Program.Executes
#print axioms JsProof.Test262.ReferencePrimitive.run_iff
#print axioms JsProof.Test262.ReferencePrimitive.check_iff
#print axioms JsProof.Test262.ReferencePrimitive.lex
#print axioms JsProof.Test262.ReferencePrimitive.Read.makeRealm
#print axioms JsProof.Test262.ReferencePrimitive.Read.holder
#print axioms JsProof.Test262.ReferencePrimitive.Read.base
#print axioms JsProof.Test262.ReferencePrimitive.Read.assertion
#print axioms JsProof.Test262.ReferencePrimitive.Read.query
#print axioms JsProof.Test262.ReferencePrimitive.Read.read
#print axioms JsProof.Test262.ReferencePrimitive.Read.code
#print axioms JsProof.Test262.ReferencePrimitive.Read.set
#print axioms JsProof.Test262.ReferencePrimitive.Read.statement
#print axioms JsProof.Test262.ReferencePrimitive.Read.evaluated
#print axioms JsProof.Test262.ReferencePrimitive.Read.queried
#print axioms JsProof.Test262.ReferencePrimitive.Read.declarations
#print axioms JsProof.Test262.ReferencePrimitive.Read.proxy
#print axioms JsProof.Test262.ReferencePrimitive.Read.write
#print axioms JsProof.Test262.ReferencePrimitive.Read.readings
#print axioms JsProof.Test262.ReferencePrimitive.Read.choose
#print axioms JsProof.Test262.ReferencePrimitive.Read.script
#print axioms JsProof.Test262.ReferencePrimitive.parse
#print axioms JsProof.Test262.ReferencePrimitive.parse_iff
#print axioms JsProof.Test262.ReferencePrimitive.Evaluates
#print axioms JsProof.Test262.ReferencePrimitive.Trace.effective
#print axioms JsProof.Test262.ReferencePrimitive.Evaluates.trace
#print axioms JsProof.Test262.ReferencePrimitive.Pass
#print axioms JsProof.Test262.ReferencePrimitive.pass_both
#print axioms JsProof.Test262.ReferencePrimitive.replay
#print axioms JsProof.Test262.ReferencePrimitive.Pass.traps
#print axioms JsProof.Test262.ReferencePrimitive.Tests.intercepted
#print axioms JsProof.Test262.ReferencePrimitive.Tests.viaOther
#print axioms JsProof.Test262.ReferencePrimitive.Tests.mismatchedRealm
#print axioms JsProof.Test262.ReferencePrimitive.Tests.wrongCounter
#print axioms JsProof.Test262.ReferencePrimitive.Tests.differentExpected
#print axioms JsProof.Test262.ReferencePrimitive.Tests.differentHome
#print axioms JsProof.Test262.ReferencePrimitive.Tests.strictAssignment
#print axioms JsProof.Test262.ReferencePrimitive.Tests.insufficient
#print axioms JsProof.Test262.ReferencePrimitive.Tests.strictDirect
#print axioms JsProof.Test262.ReferencePrimitive.Tests.sloppyIndirect
#print axioms JsProof.Test262.ReferencePrimitive.Tests.matching
#print axioms JsProof.Test262.ReferencePrimitive.Tests.extraSource
#print axioms JsProof.Test262.ReferencePrimitive.Tests.otherKind
#print axioms JsProof.Test262.ReferencePrimitive.Tests.missingDot
