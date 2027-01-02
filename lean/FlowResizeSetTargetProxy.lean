import FlowClassProxyLayers
import FlowAssignExprArithmetic
import FlowTypedArrayMember
import FlowTypedRABGate
import Test262TypedRABSetTargetProxy

/-! The proxy lookup in the BigInt helper happens before set. Adding
a symbol to the diagnostic string throws before the error constructor
can be invoked, independently of the supplied constructor behavior. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABSetTarget.Trap (hooks world iterator Raise)
open TypedRABSetTarget (prefixText)
open Flow.ProxyEffect (Reader Models single_iff)
open Flow.Linear (emit runs_iff)
open GeneratorMeta (key)
open Compound (arithmetic)

def reader (raise : Raise) : Reader ObjectBox.State Empty Empty where
  lookup i := emit fun h => (hooks raise).lookup h i .read
  trap f id target k receiver := emit fun h => (hooks raise).read h f id target k receiver
  fire := TypedIntrinsic.dispatch TypedRABSetTarget.Trap.reject

theorem models (raise : Raise) : Models machine (reader raise) (hooks raise) TypedRABSetTarget.Trap.reject :=
  ⟨fun _ => runs_iff,fun _ _ _ _ _ => runs_iff,TypedIntrinsic.dispatches _⟩

structure Interrupted : Prop where
  property : TypedIntrinsic.Read TypedRABSetTarget.Trap.reject world 1 (key "get") world.nodes.length
    (.normal (.object 2)) world
  dispatch : ∀ raise, Trace ((reader raise).lookup 1) world (.normal (some 2)) world
  computes : Trace (Flow.AssignExpr.calculate arithmetic .add
    (.primitive (.text prefixText)) (.symbol iterator)) world .typeError world
  call : ∀ raise, Trace ((reader raise).trap 2 1 3 (.symbol iterator) (.object 0))
    world .typeError world
  abrupt : ∀ raise, Trace ((reader raise).single (hooks raise).link (.symbol iterator)
    (.object 0) 0) world .typeError world

theorem interrupted_iff : Interrupted ↔ TypedRABSetTarget.Trap.Interrupted := by
  have get (raise : Raise) := single_iff (models raise) (.symbol iterator) (.object 0) 0
    (s:=world) (a:=.typeError) (t:=world)
  constructor
  · intro h
    exact ⟨TypedIntrinsic.trace_iff.mp h.property,
      fun r => Option.some.inj (Flow.Linear.trace_iff.mp (h.dispatch r)),
      Flow.AssignExpr.calculation_iff.mp (Flow.VM.execution_iff.mp h.computes),
      fun r => Option.some.inj (Flow.Linear.trace_iff.mp (h.call r)),
      fun r => (get r).mp (Flow.VM.execution_iff.mp (h.abrupt r))⟩
  · intro h
    exact ⟨TypedIntrinsic.trace_iff.mpr h.property,
      fun r => Flow.Linear.trace_iff.mpr (congrArg some (h.dispatch r)),
      Flow.VM.execution_iff.mpr (Flow.AssignExpr.calculation_iff.mpr h.computes),
      fun r => Flow.Linear.trace_iff.mpr (congrArg some (h.call r)),
      fun r => Flow.VM.execution_iff.mpr ((get r).mpr (h.abrupt r))⟩

end JsProof.Test262.ResizeSetTarget
