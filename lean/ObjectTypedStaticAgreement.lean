import ObjectTypedStaticLaws

/-!
Simulation under a different typed element layout. The only use
of the element and buffer slots is validation. The target length
and identity must agree for each candidate encountered by the machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Static
open Values

open Iteration (Record Move)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
open Species (number)
variable {S : Type}

structure Compatible (a b : Ops S) : Prop where
  hooks : a.hooks = b.hooks
  isCtor : a.constructor = b.constructor
  construct : a.construct = b.construct
  length : a.length = b.length
  put : a.put = b.put
  validates : ∀ h route value, select a h route value = select b h route value

variable {a b : Ops S} {ctx : Context} {h : Heap S} {p : Frame}

theorem Compatible.invokeEq (ok : Compatible a b) {α} (op : Operation α) :
    invoke a h op = invoke b h op := by
  cases op with
  | put => rw [invoke,invoke,ok.put]
  | length => rw [invoke,invoke,ok.length]
  | construct => rw [invoke,invoke,ok.construct]
  | call fn => cases fn <;> first | rfl | rw [invoke,invoke,call,call,ok.hooks]
  | _ => rw [invoke,invoke,ok.hooks]

theorem Compatible.performEq (ok : Compatible a b) (op : Action) :
    perform a h op = perform b h op := by
  cases op with
  | blocked | jump => rfl
  | step => rw [perform,perform,ok.hooks]
  | perform => rw [perform,perform,ok.invokeEq]

theorem Compatible.callableEq (ok : Compatible a b) (x : Value) :
    callable a h x = callable b h x := by
  cases x with
  | object => rw [callable,callable,ok.hooks]
  | _ => rfl

theorem Compatible.constructorEq (ok : Compatible a b) (x : Value) :
    constructor a h x = constructor b h x := by
  cases x with
  | object => rw [constructor,constructor,ok.isCtor]
  | _ => rfl

theorem Compatible.beginEq (ok : Compatible a b) (x : Input) :
    begin x a h = begin x b h := by
  cases x with
  | ofItems => rfl
  | «from» =>
    unfold begin
    dsimp only
    rw [ok.callableEq]

theorem Compatible.actionEq (ok : Compatible a b) :
    action ctx a h p = action ctx b h p := by
  cases p with
  | start => rw [action,action,ok.constructorEq,ok.beginEq]
  | method _ fn =>
    unfold action
    rw [ok.callableEq]
  | validate => rw [action,action,ok.validates]
  | _ => rfl

theorem Compatible.tickEq (ok : Compatible a b) : tick ctx a h p = tick ctx b h p := by
  rw [tick,tick,ok.actionEq,ok.performEq]

theorem Compatible.runEq (ok : Compatible a b) (fuel : Nat) :
    run ctx a fuel h p = run ctx b fuel h p := by
  induction fuel generalizing h p with
  | zero => rfl
  | succ fuel ih =>
    rw [run,run]
    cases stopped p with
    | some status => cases status;rfl
    | none =>
      dsimp only
      rw [ok.tickEq]
      cases tick ctx b h p with
      | none => rfl
      | some pair => cases pair;exact ih

theorem Compatible.transport (ok : Compatible a b) {out} (did : Runs ctx a h p out) :
    Runs ctx b h p out := by
  obtain ⟨n,done⟩ := did.complete
  exact sound ((ok.runEq n).symm.trans (done n (Nat.le_refl n)))

end JsProof.Objects.TypedArrays.Static
