import JModelIteratorEagerCallback

/-!
Eager iteration uses a captured next method, indexed callback arguments and a cursor carrying the accumulator. Exhaustion and abrupt steps stop immediately. Only the more branch consumes another unit of budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.EagerPlan
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
variable {S : Type}
open Iteration.Eager (Cursor Event truth failure exhausted index)
open Assignment.Closing (returnKey)
open IteratorConversion (V)
variable {ops : Hooks S} {r : Record} {c : Cursor}
  {h t : Heap S} {i : ObjectId}

def accept (ops : Hooks S) (r : Record) (c : Cursor) (v : V) : Code (Heap S) Event :=
  match c.op with
  | .every fn | .someTrue fn | .find fn | .forEach fn => callback ops r c v fn [v,index c.index]
  | .reduce fn none => proceed (.reduce fn (some v)) c.index
  | .reduce fn (some acc) => callback ops r c v fn [acc,v,index c.index]
  | .collect rev => proceed (.collect (v::rev)) c.index

theorem accept_eq (ops : Hooks S) (r : Record) (c : Cursor) (v : V) (h : Heap S) :
    effect (accept ops r c v) h = Iteration.Eager.accept ops r c h v := by
  rw [accept,Iteration.Eager.accept]
  cases c.op with
  | reduce fn acc => cases acc with
    | none => rfl
    | some => exact callback_eq _ _ _ _ _ _ _
  | collect => rfl
  | _ => exact callback_eq _ _ _ _ _ _ _

def tick (ops : Hooks S) (r : Record) (c : Cursor) : Code (Heap S) Event :=
  (Flow.TypedSequence.advance ops r).bind fun
    | .failed _ why => .done (.stop (failure why))
    | .exhausted => .done (.stop (exhausted c.op))
    | .item v => accept ops r c v

theorem tick_eq (ops : Hooks S) (r : Record) (c : Cursor) (h : Heap S) :
    effect (tick ops r c) h = Iteration.Eager.tick ops r h c := by
  rw [tick,sequence,Flow.TypedSequence.advance_effect,Iteration.Eager.tick]
  apply continue_eq
  rintro ⟨move,t⟩
  cases move with
  | item v => exact accept_eq _ _ _ _ _
  | _ => rfl

theorem tick_iff {e : Event} :
    Ends (tick ops r c) h e t ↔ Iteration.Eager.Transition ops r h c (e,t) := by
  rw [relation,Flow.Linear.runs_iff,tick_eq,Iteration.Eager.tick_iff]

def drive (ops : Hooks S) (r : Record) : Nat → Cursor → Code (Heap S) Iteration.Eager.Exit
  | 0,_ => .blocked "insufficient iterator budget"
  | fuel+1,c => (tick ops r c).bind fun
    | .more next => drive ops r fuel next
    | .stop exit => .done exit

theorem drive_eq (ops : Hooks S) (r : Record) (fuel : Nat) (c : Cursor) (h : Heap S) :
    effect (drive ops r fuel c) h = Iteration.Eager.drive ops r h c fuel := by
  induction fuel generalizing c h with
  | zero => rfl
  | succ fuel ih =>
    rw [drive,sequence,tick_eq,Iteration.Eager.drive]
    apply continue_eq
    rintro ⟨event,u⟩
    cases event with
    | more next => exact ih next u
    | stop => rfl

theorem drive_iff {fuel : Nat} {exit : Iteration.Eager.Exit} :
    Ends (drive ops r fuel c) h exit t ↔
      ∃ n, n ≤ fuel ∧ Iteration.Eager.Reaches ops r h c n (exit,t) := by
  rw [relation,Flow.Linear.runs_iff,drive_eq,Iteration.Eager.drive_iff]

theorem unseeded {v : V} {fn : ObjectId}
    (item : Ends (Flow.TypedSequence.advance ops r) h (.item v) t) :
    Ends (tick ops r ⟨.reduce fn none,0⟩) h (.more ⟨.reduce fn (some v),1⟩) t :=
  tick_iff.mpr (Iteration.Eager.first_unseeded (Flow.TypedSequence.advance_iff.mp item))

end JsProof.JSCert.Registered.EagerPlan
