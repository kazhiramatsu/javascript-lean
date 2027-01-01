import FlowForwardOps

/-! A single bound suffices for all the operations of a completed run,
including calls from indexed accessors. The source evaluator never
compares the length with the profile's budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward.Back
open Objects.Assign (indexKey lengthKey)
open Objects.FunctionDispatch.Effects (Method)
open Observation (Reflects Stable reflect_observe)
open Callback (opsFor)

theorem walk_room {S : Type} (ops : Objects.ArraySearch.Ops S)
    (h : Objects.Heap S) (i k n budget : Nat) (room : n ≤ budget) :
    Objects.FunctionDispatch.Effects.walk ops i h k n budget =
      Objects.FunctionDispatch.Effects.walk ops i h k n n := by
  induction n generalizing k budget h with
  | zero => rfl
  | succ n ih =>
    cases budget with
    | zero => exact False.elim (Nat.not_lt_zero n room)
    | succ b =>
      rw [Objects.FunctionDispatch.Effects.walk,Objects.FunctionDispatch.Effects.walk]
      cases hit : ops.get h i (indexKey k) with
      | none => rfl
      | some pair =>
        obtain ⟨tag,t⟩ := pair
        cases tag with
        | normal x =>
          exact congrArg (Option.map (Objects.Outcome.map (x :: ·)))
            (ih t (k+1) b (Nat.le_of_succ_le_succ room))
        | _ => rfl

variable (m : Module) (s : World)

theorem fixed (i k n : Nat) :
    Reflects m s (Forward.walk (reads m) i k n n)
      (fun f h => Objects.FunctionDispatch.Effects.walk (opsFor m s f).base i h k n n)
      (fun _ => id) := by
  induction n generalizing k with
  | zero => exact .pure fun _ => rfl
  | succ n ih =>
    rw [Forward.walk]
    exact (Callback.Back.readAt m s i (indexKey k)).bind fun x =>
      (ih (k+1)).map fun _ _ => rfl

theorem walk (i k n : Nat) :
    Reflects m s (Forward.walk (reads m) i k n n)
      (fun f h => Objects.FunctionDispatch.Effects.walk (opsFor m s f).base i h k n f)
      (fun _ => id) := by
  intro h r t run
  obtain ⟨state,b,all⟩ := fixed m s i k n h r t run
  refine ⟨state,max b n,fun f room => ?_⟩
  obtain ⟨a,c⟩ := Nat.max_le.mp room
  dsimp only
  rw [walk_room _ _ _ _ _ _ c]
  exact all f a

theorem size (i : Nat) :
    Reflects m s (Forward.size (reads m) i)
      (fun f h => Objects.FunctionDispatch.Effects.size (opsFor m s f).base h i)
      (fun _ => id) :=
  (Callback.Back.readAt m s i lengthKey).bind fun x => Callback.Back.convert m s x

theorem provide (i : Nat) :
    Reflects m s (Forward.provide (reads m) none i)
      (fun f h => referenceList m s f f h i) (fun _ => id) :=
  (size m s i).bind fun len => walk m s i 0 (Objects.ArraySearch.toLength len)

theorem collect (q : Input) :
    Reflects m s (Forward.collect (active m) q)
      (fun f h => Objects.FunctionDispatch.collect (referenceList m s f f) h q) (fun _ => id) := by
  cases q with
  | call => exact .pure fun _ => rfl
  | apply array =>
    cases array with
    | object i => exact provide m s i
    | symbol => exact .typeError
    | primitive v =>
      cases v <;> first | exact Reflects.pure (fun _ => rfl) | exact Reflects.typeError

theorem invoke (i : Nat) (arg : Val) (args : List Val) :
    Reflects m s (.send (.invoke i arg args))
      (fun f h => referenceInvoke m s f h i arg args) (fun _ => id) :=
  reflect_observe (Stable.request m i arg args) s

theorem run (arg : Val) (q : Input) (target : Val) :
    Reflects m s (Forward.run (active m) arg q target)
      (fun f => reference m s f f arg q target) (fun _ => id) := by
  cases target with
  | object i =>
    intro h r t ran
    rw [Forward.run,Runs.read_iff] at ran
    change Runs _ (if enabled m h i then _ else _) _ _ _ at ran
    cases on : enabled m h i with
    | true =>
      rw [on,ite_eq_left rfl] at ran
      have agree : Reflects m s
          (Act.bind (Forward.collect (active m) q) (fun xs => .send (.invoke i arg xs)))
          (fun f u => Objects.FunctionDispatch.forward (referenceList m s f f)
            (referenceInvoke m s f) u i arg q) (fun _ => id) :=
        (collect m s q).bind fun xs => invoke m s i arg xs
      obtain ⟨state,n,ok⟩ := agree h r t ran
      refine ⟨state,n,fun k room => ?_⟩
      dsimp only
      rw [reference,Objects.FunctionDispatch.run,on]
      exact ok k room
    | false =>
      rw [on] at ran
      obtain ⟨eq,rfl⟩ := Runs.done_iff.mp ran
      refine ⟨rfl,0,fun k _ => ?_⟩
      dsimp only
      rw [reference,Objects.FunctionDispatch.run,on]
      cases r <;> cases eq
      rfl
  | _ => exact .typeError

theorem applyWith (method : Method) (target arg array : Val) :
    Reflects m s (Forward.applyWith (active m) method target arg array)
      (fun f => referenceApply m s f f method target arg array) (fun _ => id) := by
  cases method <;> cases array <;>
    first | exact Reflects.typeError | exact run m s arg (.apply _) _

end JsProof.Flow.Forward.Back
