import FlowKeyedSchedule
import FlowLinearOptional
import ObjectKeyedForEach

/-!
A cursor refers to a physical slot. The scan observes the live table
at the time of the step and skips each tombstone. Closing is permanent
even when later writes append new entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedWalk
open Objects Flow.Linear
open Keyed (Entry Table Cursor Scan Advanced History)
open KeyedGate (Trace)
variable {S E : Type} {s t : S} {xs : Table} {c : Cursor} {scan : Scan}
  {i fuel : Nat} {read : S → Option Table} {callback : Keyed.Callback S E}
  {r : History S E}


def seek : Table → Code S (Option (Entry × Nat))
  | [] => .done none
  | some e::_ => .done (some (e,0))
  | none::xs => .read fun _ =>
    (seek xs).bind fun next => .done (next.map fun (e,n) => (e,n+1))

theorem seek_eq (xs : Table) (s : S) : effect (seek xs) s = some (Keyed.seek xs,s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | some => rfl
    | none => rw [seek,effect,Flow.Linear.sequence,ih,Keyed.seek];rfl

def advance (xs : Table) : Cursor → Code S Scan
  | .closed => .done .done
  | .openAt i => (seek (xs.drop i)).bind fun
    | none => .done .done
    | some (e,n) => .done (.yield e (i+(n+1)))

theorem advance_eq (xs : Table) (c : Cursor) (s : S) :
    effect (advance xs c) s = some (Keyed.advance xs c,s) := by
  cases c with
  | closed => rfl
  | openAt i =>
    rw [advance,Flow.Linear.sequence,seek_eq,Keyed.advance]
    cases Keyed.seek (xs.drop i) <;> rfl

theorem advance_iff :
    Trace (advance xs c) s scan t ↔ Advanced xs c scan ∧ s = t := by
  rw [Trace,trace_iff,advance_eq,Option.some.injEq,Prod.mk.injEq,Keyed.advance_iff]

theorem closed (later : Table) (s : S) : Trace (advance later .closed) s .done s :=
  advance_iff.mpr ⟨.closed,rfl⟩

theorem yield_progress {e : Entry} {j : Nat}
    (ran : Trace (advance xs (.openAt i)) s (.yield e j) t) : i < j := by
  obtain ⟨step,_⟩ := advance_iff.mp ran
  cases step with
  | live => exact Nat.succ_le_succ (Nat.le_add_right _ _)

end JsProof.Test262.KeyedWalk
