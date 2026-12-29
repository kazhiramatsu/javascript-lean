import ObjectStringRawPlan

/-! One unit of budget authorizes the next indexed Get and its
following substitution when needed. An abrupt first read can finish
even when the captured length is larger than the budget. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.StringRaw
open Values (Text)
open Compound (chain)
variable {S : Type}

def scan (ops : Ops S) (source : ObjectId) (h : Heap S)
    (k : Nat) (args : List Value) (a : Text) : Nat → Nat → Option (Outcome S Text)
  | 0,_ => some (.normal a,h)
  | _+1,0 => none
  | remaining+1,fuel+1 =>
    chain (advance ops h source k remaining args a) fun b t =>
      scan ops source t (k+1) args.tail b remaining fuel
termination_by structural _ fuel => fuel

inductive Visits (ops : Ops S) (source : ObjectId) :
    Heap S → Nat → List Value → Text → Nat → Outcome S Text → Nat → Prop where
  | done : Visits ops source h k args a 0 (.normal a,h) 0
  | typeError : Advanced ops h source k remaining args a (.typeError,t) →
      Visits ops source h k args a (remaining+1) (.typeError,t) 1
  | thrown : Advanced ops h source k remaining args a (.throwValue e,t) →
      Visits ops source h k args a (remaining+1) (.throwValue e,t) 1
  | more : Advanced ops h source k remaining args a (.normal b,t) →
      Visits ops source t (k+1) args.tail b remaining out work →
      Visits ops source h k args a (remaining+1) out (work+1)

variable {ops : Ops S} {source : ObjectId} {h t : Heap S} {k n work fuel : Nat}
  {a b : Text} {args : List Value} {out : Outcome S Text}

theorem Visits.run (steps : Visits ops source h k args a n out work) (room : work ≤ fuel) :
    scan ops source h k args a n fuel = some out := by
  induction steps generalizing fuel with
  | done => rw [scan]
  | typeError bad | thrown bad =>
    cases fuel with
    | zero => cases room
    | succ f => rw [scan,advance_iff.mpr bad];rfl
  | more got _ ih =>
    cases fuel with
    | zero => cases room
    | succ f =>
      rw [scan,advance_iff.mpr got]
      exact ih (Nat.le_of_succ_le_succ room)

theorem scan_iff : scan ops source h k args a n fuel = some out ↔
    ∃ work, Visits ops source h k args a n out work ∧ work ≤ fuel := by
  refine ⟨?_,fun ⟨_,steps,room⟩ => steps.run room⟩
  induction fuel generalizing n h k args a with
  | zero =>
    cases n with
    | zero => intro eq; cases eq; exact ⟨0,.done,Nat.zero_le _⟩
    | succ => intro eq; cases eq
  | succ f ih =>
    cases n with
    | zero => intro eq; cases eq; exact ⟨0,.done,Nat.zero_le _⟩
    | succ n =>
      intro ok
      rw [scan,chain] at ok
      obtain ⟨⟨c,u⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
      have reached := advance_iff.mp first
      cases c with
      | typeError => cases rest; exact ⟨1,.typeError reached,Nat.succ_le_succ (Nat.zero_le _)⟩
      | throwValue => cases rest; exact ⟨1,.thrown reached,Nat.succ_le_succ (Nat.zero_le _)⟩
      | normal b =>
        obtain ⟨w,steps,limit⟩ := ih rest
        exact ⟨w+1,.more reached steps,Nat.succ_le_succ limit⟩

theorem Visits.count (steps : Visits ops source h k args a n (.normal b,t) work) :
    work = n := by
  generalize eq : (Completion.normal b,t) = result at steps
  induction steps with
  | done => rfl
  | typeError | thrown => cases eq
  | more _ _ ih => exact congrArg Nat.succ (ih eq)

theorem Visits.bound (steps : Visits ops source h k args a n out work) : work ≤ n := by
  induction steps with
  | done => exact Nat.zero_le _
  | typeError | thrown => exact Nat.succ_le_succ (Nat.zero_le _)
  | more _ _ ih => exact Nat.succ_le_succ ih

end JsProof.Objects.StringRaw
