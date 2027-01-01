import FlowCallbackBack

/-!
Use the actual strict evaluator to interpret each Test262 Get,
conversion and call. One reference outcome suffices to recover an
execution, even if a getter throws before the list budget runs out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward
open Objects.Assign (indexKey lengthKey)
open Objects.FunctionDispatch (ListFrom Invoke)
open Objects.FunctionDispatch.Effects (Method)
open Callback (opsFor)
open Observation (Match observe observe_sound)

def enabled (m : Module) (h : Heap) (i : Nat) : Bool := (Module.callableIn m h i).isSome

def referenceInvoke (m : Module) (s : World) (fuel : Nat) : Invoke Slots :=
  fun h i receiver args => observe m s fuel h (.send (.invoke i receiver args))

def referenceList (m : Module) (s : World) (fuel budget : Nat) : ListFrom Slots :=
  Objects.FunctionDispatch.Effects.provide (opsFor m s fuel).base budget

def reference (m : Module) (s : World) (fuel budget : Nat) (arg : Val) (q : Input)
    (target : Val) (h : Heap) :=
  Objects.FunctionDispatch.run (enabled m) (referenceList m s fuel budget)
    (referenceInvoke m s fuel) h arg q target

def referenceApply (m : Module) (s : World) (fuel budget : Nat) (method : Method)
    (target arg array : Val) (h : Heap) :=
  Objects.FunctionDispatch.Effects.applyWith method (enabled m) (opsFor m s fuel).base budget
    (referenceInvoke m s fuel) h target arg array

namespace Replay
variable (m : Module) (s : World) (fuel : Nat)

theorem walk (h : Heap) (i k n budget : Nat) :
    Match (system m) s h (Forward.walk (reads m) i k n n)
      (Objects.FunctionDispatch.Effects.walk (opsFor m s fuel).base i h k n budget) id := by
  induction n generalizing h k budget with
  | zero => exact .pure rfl
  | succ n ih =>
    cases budget with
    | zero => intro _ _ bad; cases bad
    | succ b =>
      rw [Forward.walk,Objects.FunctionDispatch.Effects.walk]
      refine ((Callback.implements m s fuel).get h i (indexKey k)).bind fun x u => ?_
      exact (ih u (k+1) b).map fun _ => rfl

theorem size (h : Heap) (i : Nat) :
    Match (system m) s h (Forward.size (reads m) i)
      (Objects.FunctionDispatch.Effects.size (opsFor m s fuel).base h i) id :=
  ((Callback.implements m s fuel).get h i lengthKey).bind fun x t =>
    (Callback.implements m s fuel).convert t x

theorem provide (h : Heap) (i budget : Nat) :
    Match (system m) s h (Forward.provide (reads m) none i)
      (referenceList m s fuel budget h i) id :=
  (size m s fuel h i).bind fun n t => walk m s fuel t i 0 (Objects.ArraySearch.toLength n) budget

theorem collect (h : Heap) (q : Input) (budget : Nat) :
    Match (system m) s h (Forward.collect (active m) q)
      (Objects.FunctionDispatch.collect (referenceList m s fuel budget) h q) id := by
  cases q with
  | call => exact .pure rfl
  | apply array =>
    cases array with
    | object i => exact provide m s fuel h i budget
    | symbol => exact .typeError
    | primitive v =>
      cases v <;> first | exact Match.pure rfl | exact Match.typeError

theorem run (h : Heap) (arg : Val) (q : Input) (target : Val) (budget : Nat) :
    Match (system m) s h (Forward.run (active m) arg q target)
      (reference m s fuel budget arg q target h) id := by
  cases target with
  | object i =>
    rw [Forward.run,reference,Objects.FunctionDispatch.run]
    apply Match.read
    change Match _ _ _ (if enabled m h i then _ else _) _ _
    split
    · rw [Objects.FunctionDispatch.forward]
      exact (collect m s fuel h q budget).bind (fun _ t => observe_sound m s fuel t _)
    · exact .typeError
  | _ => exact .typeError

theorem applyWith (h : Heap) (method : Method) (target arg array : Val) (budget : Nat) :
    Match (system m) s h (Forward.applyWith (active m) method target arg array)
      (referenceApply m s fuel budget method target arg array h) id := by
  cases method <;> cases array <;>
    first | exact Match.typeError | exact run m s fuel h arg (.apply _) _ budget

end Replay
end JsProof.Flow.Forward
