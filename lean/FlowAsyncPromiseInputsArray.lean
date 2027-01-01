import FlowAsyncPromiseInputsFault

/-!
Evaluate all array entries in order before starting to subscribe.
The allocated array identity and the identity of the eventual result
remain distinct, even for an empty array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInputsComposition
open AsyncPromiseInputs
open AsyncPromiseOrder (State Listener Entry)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open AsyncPromiseOrderComposition (collect collect_eq)
open PromiseMethodComposition (evaluate evaluate_exact)

def entries := Flow.Events.compile (evaluate {})

theorem entries_eq (xs : List PromiseMethod.Expr) (w : World) :
    effect (entries xs) w = readArray w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    unfold entries at *
    rw [Flow.Events.compile,Flow.Linear.sequence,
      PromiseNative.returned (evaluate_exact w {} x),readArray]
    cases w.eval {} x with
    | none => rfl
    | some p =>
      obtain ⟨v,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,ih]
      cases readArray t xs with
      | none => rfl
      | some q => cases q; rfl

def gather (op : AsyncPromiseIter.Op) (identity : Async.Value) (xs : List PromiseMethod.Expr) : Code Origin :=
  (lift (entries xs)).bind fun vs => .read fun s =>
    (collect op vs).bind fun _ => .done (.array identity (s.makeGroup op vs.length))

theorem gather_eq (op : AsyncPromiseIter.Op) (a : Async.Value) (xs : List PromiseMethod.Expr) (s : State) :
    effect (gather op a xs) s = dense s op a xs := by
  rw [gather,Flow.Linear.sequence,lift_eq,entries_eq,dense]
  cases readArray s.world xs with
  | none => rfl
  | some p =>
    obtain ⟨vs,w⟩ := p
    dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
    rw [effect,Flow.Linear.sequence,collect_eq]
    cases AsyncPromiseOrder.collect (s.replace w) op vs with
    | none => rfl
    | some q => cases q; rfl

theorem entries_first {op : AsyncPromiseIter.Op} {a : Async.Value} {xs : List PromiseMethod.Expr}
    {s t : State} {o : Origin} :
    Flow.Runs machine (gather op a xs) s o t ↔ ∃ vs w v,
      Flow.Runs machine (entries xs) s.world vs w ∧
      Flow.Runs machine (collect op vs) (s.replace w) v t ∧
      o = .array a ((s.replace w).makeGroup op vs.length) := by
  rw [Flow.Linear.runs_iff,gather_eq,eager_iff]
  constructor
  · rintro ⟨vs,w,v,read,go,eq⟩
    refine ⟨vs,w,v,Flow.Linear.runs_iff.mpr ?_,Flow.Linear.runs_iff.mpr ?_,eq⟩
    · rwa [entries_eq]
    · rwa [collect_eq]
  · rintro ⟨vs,w,v,read,go,eq⟩
    rw [Flow.Linear.runs_iff,entries_eq] at read
    rw [Flow.Linear.runs_iff,collect_eq] at go
    exact ⟨vs,w,v,read,go,eq⟩

def input (op : AsyncPromiseIter.Op) : Source → Code Origin
  | .broken bad => .read fun s => .write (argumentState s bad) (lift (abrupt bad))
  | .namedArray => .read fun s => fetch (s.world.read "arg") fun a => gather op a []
  | .dense xs => (lift (evaluate {} .newObject)).bind fun a => gather op a xs

theorem input_eq (op : AsyncPromiseIter.Op) (arg : Source) (s : State) :
    effect (input op arg) s = acquire s op arg := by
  cases arg with
  | broken bad => exact reject_eq bad (argumentState s bad)
  | namedArray =>
    rw [input,effect,acquire]
    cases s.world.read "arg" with
    | none => rfl
    | some a => exact gather_eq op a [] s
  | dense xs =>
    rw [input,Flow.Linear.sequence,lift_eq,
      PromiseNative.returned (evaluate_exact s.world {} .newObject),acquire]
    cases s.world.eval {} .newObject with
    | none => rfl
    | some p => obtain ⟨a,w⟩ := p; exact gather_eq op a xs (s.replace w)

end JsProof.Test262.AsyncPromiseInputsComposition
