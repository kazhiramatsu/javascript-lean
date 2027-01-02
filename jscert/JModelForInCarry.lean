import JModelImmutableMachine
import Test262ForInReturnFlow

/-!
A for-in machine with a completion register. Hidden names consume a
cursor step without running user code. Continuing exits supply the value
for UpdateEmpty in the next iteration. All other exits stop immediately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInCarry
open Test262 Test262.ForInReturn
open Objects (Heap)
open Objects.ForIn (step Cursor)
open Values (Text)
open ForOf (Exit Scalar)
open Flow.Linear (Code effect fetch)
open AsyncMachine (Ends)

abbrev Actions (S : Type) := Text → Code (Heap S) Exit
abbrev Report := List Text × Exit

variable {S : Type}

def walk (acts : Actions S) (labels : List String) : Nat → Scalar → Cursor →
    Code (Heap S) Report
  | 0,_,_ => .blocked "for-in exhausted its bound"
  | n+1,p,c => .read fun h => fetch (step h c) fun
    | .done => .done ([],.normal (some p))
    | .skip next => walk acts labels n p next
    | .emit k next => (acts k).bind fun e =>
      if e.continues labels then
        (walk acts labels n (e.carried p) next).bind fun tail => .done (k::tail.1,tail.2)
      else .done ([k],e.fill (some p))

def Models (acts : Actions S) (f : Body S) := ∀ k h, effect (acts k) h = f k h

def pack (out : ForInReturn.Outcome S) : Report × Heap S := ((out.keys,out.exit),out.heap)

variable {acts : Actions S} {f : Body S} {lbl : List String} {p : Scalar} {n : Nat}
  {c : Cursor} {h : Heap S} {out : ForInReturn.Outcome S}

theorem effect_eq (ok : Models acts f) (lbl : List String) (n : Nat) (p : Scalar)
    (h : Heap S) (c : Cursor) :
    effect (walk acts lbl n p c) h = (ForInReturn.run f lbl n p h c).map pack := by
  induction n generalizing p h c with
  | zero => rfl
  | succ n ih =>
    rw [walk,effect,Flow.Linear.lookup,ForInReturn.run]
    cases step h c with
    | none => rfl
    | some advance =>
      cases advance with
      | done => rfl
      | skip next => exact ih p h next
      | emit k next =>
        dsimp only [Bind.bind,Option.bind]
        rw [Flow.Linear.sequence,ok k]
        cases f k h with
        | none => rfl
        | some pair =>
          obtain ⟨e,t⟩ := pair
          dsimp only [Bind.bind,Option.bind]
          cases again : e.continues lbl with
          | false => rfl
          | true =>
            rw [ite_eq_left (Eq.refl true),Flow.Linear.sequence,ih]
            cases ForInReturn.run f lbl n (e.carried p) t next with
            | none => rfl
            | some tail => rfl

def Reached (acts : Actions S) (lbl : List String) (n : Nat) (p : Scalar)
    (h : Heap S) (c : Cursor) (out : ForInReturn.Outcome S) :=
  Ends (walk acts lbl n p c) h (out.keys,out.exit) out.heap

theorem reached_iff (ok : Models acts f) :
    Reached acts lbl n p h c out ↔ ForInReturn.run f lbl n p h c = some out := by
  rw [Reached,AsyncMachine.relation,Flow.Linear.runs_iff,effect_eq ok]
  cases ForInReturn.run f lbl n p h c with
  | none => exact ⟨fun eq => (nomatch eq),fun eq => nomatch eq⟩
  | some a =>
    change some (pack a) = some (pack out) ↔ _
    exact ⟨fun eq => congrArg some (congrArg
        (fun z : Report × Heap S => ({keys := z.1.1,exit := z.1.2,heap := z.2} :
          ForInReturn.Outcome S)) (Option.some.inj eq)),
      fun eq => congrArg some (congrArg pack (Option.some.inj eq))⟩

theorem trace_iff (ok : Models acts f) :
    Reached acts lbl n p h c out ↔ ∃ m ≤ n, ForInReturn.Trace f lbl m p h c out :=
  (reached_iff ok).trans ForInReturn.run_iff

end JsProof.JSCert.Registered.ForInCarry
