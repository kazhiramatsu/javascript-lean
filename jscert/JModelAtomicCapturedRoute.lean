import JModelAtomicGate
import Test262AtomicCaptured

/-!
The gate validates the original view and then calls the index converter.
Later effects are an arbitrary continuation. On a private notification
with the count omitted, return zero without invoking that continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicCapturedRoute
open Test262 Test262.AtomicCaptured
open AtomicAccess (Location Fault)
open AsyncMachine (Ends)
open Flow.Linear (Code)
abbrev Answer := Except Fault Nat
abbrev Next := Location → Code AtomicCaptured.State Answer
variable {m : Change} {f : Form} {s t : AtomicCaptured.State} {a : Answer}
    {loc : Location} {resume : Resume}

def later (resume : Resume) : Next := fun loc =>
  .action (fun s => some (resume loc s)) "unsupported queue action"

def rest (f : Form) (m : Change) (k : Next) (loc : Location) : Code AtomicCaptured.State Answer :=
  match f with
  | .missing => .read fun s => if isShared m.shared s.capacity then k loc else .done (.ok 0)
  | _ => k loc

theorem rest_iff : Ends (rest f m (later resume) loc) s a t ↔
    f.rest m resume loc s = (a,t) := by
  have call : Ends (later resume loc) s a t ↔ resume loc s = (a,t) := by
    rw [later,AsyncMachine.action_iff,Option.some.injEq]
  cases f with
  | missing =>
    rw [rest,AsyncMachine.relation,Flow.Runs.read_iff,← AsyncMachine.relation,Form.rest]
    cases isShared m.shared s.capacity with
    | true => exact call
    | false =>
      change Ends (.done (.ok 0)) s a t ↔ (Except.ok 0,s) = (a,t)
      rw [AsyncMachine.relation,Flow.Runs.done_iff,Prod.mk.injEq]
  | _ => exact call

def invoke (f : Form) (m : Change) (k : Next) :=
  AtomicGate.perform f.op (Form.target m) m.convert (rest f m k)

theorem invoke_iff : Ends (invoke f m (later resume)) s a t ↔
    f.perform m resume s = (a,t) := by
  rw [invoke,Form.perform,AtomicAccess.invoke]
  cases hit : AtomicAccess.access f.op (Form.target m) m.convert s with
  | mk answer state =>
    cases answer with
    | error err =>
      have denied := AtomicGate.halts hit (rest f m (later resume))
      constructor
      · intro done
        obtain ⟨rfl,rfl⟩ := AsyncMachine.unique denied done
        rfl
      · intro eq
        cases eq
        exact denied
    | ok loc => exact (AtomicGate.continues hit).trans rest_iff

theorem skipped (good : f.compatible m = true) (prior : Nat) (k : Next) :
    Ends (invoke f m k) (m.begin prior) f.result (m.endState prior) := by
  have form := (compatible_iff.mp good).1
  cases h : m.growing with
  | true =>
    have denied := AtomicGate.halts (grew good h prior).1 (rest f m k)
    rw [h] at form
    cases f <;> cases form <;> exact denied
  | false =>
    obtain ⟨access,_,privateNow⟩ := shrank good h prior
    rw [invoke,AtomicGate.continues access]
    rw [h] at form
    cases f <;> cases form
    rw [rest,AsyncMachine.relation,Flow.Runs.read_iff,privateNow]
    exact .done

end JsProof.JSCert.Registered.AtomicCapturedRoute
