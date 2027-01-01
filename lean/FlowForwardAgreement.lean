import FlowForwardProfile

/-! An exact comparison for all arguments, all callable sets and all
implementations of the target. The target executes as a request so the
caller cannot supply a result in place of the call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Forward.Profile
open Objects.FunctionDispatch (Invoke ListFrom)
open Objects.FunctionDispatch.Effects (Method)
open Objects.ArraySearch (Ops)
open Observation (exit)

abbrev Enabled (S : Type) := Objects.Heap S → Nat → Bool
variable {S : Type} {h t : Objects.Heap S} {out : Objects.Completion Val}

def hooks (enabled : Enabled S) (provider : Nat → Code S (List Val)) :
    Hooks (Objects.Heap S) Call where
  enabled := enabled
  provide := provider
  invoke := fun i arg args => .send ⟨i,arg,args⟩

def basic (enabled : Enabled S) (read : ListFrom S) : Hooks (Objects.Heap S) Call :=
  hooks enabled (fun i => lift fun s => read s i)

def arrayLike (enabled : Enabled S) (ops : Ops S) (fuel : Nat) :
    Hooks (Objects.Heap S) Call :=
  hooks enabled (Forward.provide (reads ops) (some fuel))

variable {invoke : Invoke S} {enabled : Enabled S} {read : ListFrom S} {ops : Ops S}
  {q : Input} {arg target array : Val} {fuel : Nat} {method : Method}
  {provider : Nat → Code S (List Val)}

theorem invoke_match (i : Nat) (receiver : Val) (args : List Val) :
    Match (plain (expand invoke)) h (.send ⟨i,receiver,args⟩) (invoke h i receiver args) := by
  apply Corresponds.exact_iff.mpr
  intro x u
  rw [Runs.send_iff, and_iff_right (show (plain (expand invoke)).permit _ _ from trivial)]
  exact Runs.action_iff

theorem collect {sys : Sys S}
    (ok : ∀ i, Match sys h (provider i) (read h i)) :
    Match sys h (Forward.collect (hooks enabled provider) q)
      (Objects.FunctionDispatch.collect read h q) := by
  cases q with
  | call => exact Corresponds.pure rfl
  | apply array =>
    cases array with
    | object i => exact ok i
    | symbol => exact Corresponds.pure rfl
    | primitive v => cases v <;> exact Corresponds.pure rfl

theorem dispatch
    (ok : ∀ i, Match (plain (expand invoke)) h (provider i) (read h i)) :
    Match (plain (expand invoke)) h (Forward.run (hooks enabled provider) arg q target)
      (Objects.FunctionDispatch.run enabled read invoke h arg q target) := by
  cases target with
  | object i =>
    rw [Forward.run,Objects.FunctionDispatch.run]
    apply Corresponds.read
    change Match _ h (if enabled h i then _ else _) _
    cases on : enabled h i with
    | false => exact Corresponds.pure rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,Objects.FunctionDispatch.forward]
      exact (collect ok).bind fun xs _ => invoke_match i arg xs
  | _ => exact Corresponds.pure rfl

theorem run :
    Match (plain (expand invoke)) h (Forward.run (basic enabled read) arg q target)
      (Objects.FunctionDispatch.run enabled read invoke h arg q target) :=
  dispatch (fun i => Match.lifted (fun s => read s i))

theorem applyWith :
    Match (plain (expand invoke)) h
      (Forward.applyWith (arrayLike enabled ops fuel) method target arg array)
      (Objects.FunctionDispatch.Effects.applyWith method enabled ops fuel invoke h target arg array) := by
  cases method <;> cases array <;>
    first | exact Corresponds.pure rfl | exact dispatch (fun i => provide ops i fuel h)

theorem run_iff :
    VM.Trace (expand invoke) (VM.start (Forward.run (basic enabled read) arg q target) h)
        (VM.start (.done (exit id out)) t) ↔
    Objects.FunctionDispatch.run enabled read invoke h arg q target = some (out,t) :=
  VM.execution_iff.trans run.iff

theorem apply_iff :
    VM.Trace (expand invoke)
        (VM.start (Forward.applyWith (arrayLike enabled ops fuel) method target arg array) h)
        (VM.start (.done (exit id out)) t) ↔
    Objects.FunctionDispatch.Effects.applyWith method enabled ops fuel invoke h target arg array =
      some (out,t) :=
  VM.execution_iff.trans applyWith.iff

theorem normal_iff {i j : Nat} {v : Val} (on : enabled h i = true) :
    Runs (plain (expand invoke))
        (Forward.applyWith (arrayLike enabled ops fuel) method (.object i) arg (.object j))
        h (.ok v) t ↔
    ∃ xs s, Objects.FunctionDispatch.Effects.Collected ops h j fuel xs s ∧
      invoke s i arg xs = some (.normal v,t) :=
  (Match.iff (out := .normal v) applyWith).trans
    (Objects.FunctionDispatch.Effects.returned_iff on)

theorem abrupt_iff {i j : Nat} {error : Option Val} (on : enabled h i = true) :
    Runs (plain (expand invoke))
        (Forward.applyWith (arrayLike enabled ops fuel) method (.object i) arg (.object j))
        h (exit id (Objects.FunctionDispatch.Effects.failure error)) t ↔
    Objects.FunctionDispatch.Effects.Failed ops h j fuel error t ∨
      ∃ xs s, Objects.FunctionDispatch.Effects.Collected ops h j fuel xs s ∧
        invoke s i arg xs = some (Objects.FunctionDispatch.Effects.failure error,t) :=
  applyWith.iff.trans (Objects.FunctionDispatch.Effects.aborted_iff on)

end JsProof.Flow.Forward.Profile
