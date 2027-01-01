import Test262ModuleAwait
import FlowLinear

/-! A module wait is a finite sequence of actual FIFO transitions.
    The suspended continuation carries the current promise records,
    error identities and jobs. No module effects run until it resumes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleExecComposition
open Flow.Linear (effect fetch machine)
open Modules
open Flow (Runs)

variable {W : Type}

def pump : Nat → Await.Wait → Flow.Linear.Code W Await.Result
  | 0,_ => .blocked "await budget exhausted"
  | n+1,s => .read fun _ => fetch (Await.advance s) fun
    | .done r => .done r
    | .more t => pump n t

def wait (start : Option Await.Wait) : Flow.Linear.Code W Await.Result :=
  fetch start (pump 8)

theorem pump_eq (n : Nat) (s : Await.Wait) (w : W) :
    effect (pump n s) w = (Await.pump n s).map fun r => (r,w) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [pump,effect,Await.pump]
    cases Await.advance s with
    | none => rfl
    | some step => cases step with
      | done => rfl
      | more t => exact ih t

theorem wait_eq (start : Option Await.Wait) (w : W) :
    effect (wait start) w = (Await.wait start).map fun r => (r,w) := by
  cases start with
  | none => rfl
  | some s => exact pump_eq _ _ _

theorem wait_iff {start : Option Await.Wait} {w u : W} {r : Await.Result} :
    Runs machine (wait start) w r u ↔ Await.wait start = some r ∧ w = u := by
  rw [Flow.Linear.runs_iff,wait_eq]
  cases Await.wait start with
  | none =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad.1
  | some x =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩; cases eq; rfl

theorem resumed {start : Option Await.Wait} {w u : W} {r : Await.Result}
    (h : Runs machine (wait start) w r u) :
    ∃ s, start = some s ∧ Await.Resumes s r := Await.wait_sound (wait_iff.mp h).1

theorem reaction_order (e : Runtime.Error) (w : W) :
    Runs machine (wait (Await.chained e)) w
      ⟨[.callback 1 e,.assimilate 1 2,.forward 1,.resume],some e⟩ w :=
  wait_iff.mpr ⟨Await.reaction_order e,rfl⟩

end JsProof.Test262.ModuleExecComposition
