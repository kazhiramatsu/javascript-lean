import Test262StringPointApplyArgs

/-! The argument list is collected before codePointAt checks this.
The witness keeps the length/index reads for apply, the original
this argument, the call's effects and the exact assertion result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

namespace JsProof.Test262.StringPointApply
open Objects
open StringScripts (World State getter Argument)
open PrimitiveHome (key)
open Values (Datum Text)
open FunctionDispatch (Request collect)
open FunctionDispatch.Effects (Collected collected_iff)

def read := FunctionDispatch.Effects.provide (ArrayCallback.Dense.base getter) 1

def Pack.expected : Pack → List Objects.Value
  | .direct d | .array d => values d
  | .omitted => []

theorem actuals (packed : Packed h p q t) :
    collect read t q = some (.normal p.expected,t) := by
  cases packed with
  | omitted | direct => rfl
  | @array p o init _ _ =>
    have small : (values p).length ≤ 1 := by
      cases p with
      | none => exact Nat.zero_le _
      | some => exact Nat.le_refl _
    have bound : (values p).length ≤ Arrays.maxLength := Nat.le_trans small (by decide)
    have object : o = ArrayCallback.Dense.buffer (some 1) (values p) := by
      rw [Arrays.literal,List.length_map,ite_eq_left bound] at init
      exact (Option.some.inj init).symm
    have node : (h.allocate o).2.node h.nodes.length =
        some (ArrayCallback.Dense.buffer (some 1) (values p)) :=
      (h.node_allocate o).trans (congrArg some object)
    obtain ⟨n,s,measured,len,positions⟩ := FunctionDispatch.DenseApply.collected getter node bound
    exact collected_iff.mpr ⟨n,s,measured,Nat.le_trans len small,positions⟩

theorem identical (arg : Datum) (a : Packed h (.direct (some arg)) x t)
    (b : Packed h (.array (some arg)) y u) :
    collect read t x = some (.normal [.primitive arg],t) ∧
    collect read u y = some (.normal [.primitive arg],u) := ⟨actuals a,actuals b⟩

def enabled (_ : World) (i : ObjectId) := decide (i = method.id)

def result (r : Strings.Trace State) : Outcome State Objects.Value :=
  (r.result.map Objects.Value.primitive,r.heap)

def invoke : FunctionDispatch.Invoke State := fun h _ v xs =>
  (method.plan v xs |>.run StringCalls.ops h).map result

def invokeCheck (h : World) (c : Call) (expected : StringScripts.Expected) : Option World := do
  let (v,q,t) ← prepare h c
  let (.normal xs,u) ← collect read t q | none
  let trace ← (method.plan v xs).run StringCalls.ops u
  if expected.test trace then some trace.heap else none

theorem indices (ok : collect read h (.apply (.object i)) = some (.normal xs,t)) :
    Collected (ArrayCallback.Dense.base getter) h i 1 xs t := collected_iff.mp ok

theorem borrowed_call {h : World} {v : Objects.Value} {q xs u r}
    (actuals : collect read h q = some (.normal xs,u))
    (body : (method.plan v xs).run StringCalls.ops u = some r) :
    FunctionDispatch.run enabled read invoke h v q method.value = some (result r) :=
  (FunctionDispatch.callable (show enabled h method.id = true from rfl)).mpr
    (.called actuals (by rw [invoke,body]; rfl))

def Invoked (h : World) (c : Call) (expected : StringScripts.Expected) (final : World) : Prop :=
  ∃ v q t xs u r,
    Prepared h c v q t ∧
    collect read t q = some (.normal xs,u) ∧
    (∀ i, q = .apply (.object i) → Collected (ArrayCallback.Dense.base getter) t i 1 xs u) ∧
    FunctionDispatch.run enabled read invoke t v q method.value = some (result r) ∧
    Strings.Executes StringCalls.ops u (method.plan v xs) r ∧
    Strings.Effects StringCalls.ops u r.events r.result r.heap ∧
    StringScripts.Observed r expected ∧ r.heap = final

theorem invoked (ok : invokeCheck h c expected = some t) : Invoked h c expected t := by
  obtain ⟨⟨v,q,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tag,w⟩,actuals,rest⟩ := Assign.bind_some_iff.mp rest
  cases tag with
  | normal vs =>
    obtain ⟨trace,run,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next same =>
      cases done
      have executed := Strings.run_iff.mp run
      refine ⟨v,q,u,vs,w,trace,prepared first,actuals,?_,borrowed_call actuals run,
        executed,Strings.effects executed,StringScripts.observed same,rfl⟩
      rintro i rfl
      exact indices actuals
    next => cases done
  | _ => cases rest

end JsProof.Test262.StringPointApply
