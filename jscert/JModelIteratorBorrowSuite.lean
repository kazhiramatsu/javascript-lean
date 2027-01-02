import JModelIteratorBorrowValue

/-!
Preserve the exact order of the independent borrowed method groups and the per-value calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBorrow
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect)
open IteratorTrace (Memory Cell root Response)
open GeneratorMeta (V guarded)
open Iteration.Helper (Request)
open IteratorLive (Body)
open IteratorPass (Receiver Borrow)
open IteratorReplacement (Start Capture Access Perform)
variable {i : ObjectId} {h t : Memory} {self v : V} {q : Request} {b : Body}
  {fixed cls : Bool} {s : IteratorLive.State} {r : Receiver} {rs : List Receiver}
  {x : Borrow} {xs : List Borrow} {goal : Option Values.Datum}
  {items : List IteratorInputs.Atom} {vs : List V} {p : IteratorPass.Program}
open IteratorPass (BorrowedAll borrows Checked checkList expect)

theorem groups : BorrowedAll b xs ↔ Series.Inspect (Group false) b xs := by
  induction xs with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons x xs ih =>
    rw [Series.inspect_cons,← borrowed_iff,← ih]
    exact ⟨fun | .cons first rest => ⟨first,rest⟩,fun ⟨first,rest⟩ => .cons first rest⟩

theorem borrows_iff : Series.Inspect (Group true) b xs ↔ borrows b xs = true :=
  IteratorSchedule.all (one := IteratorPass.borrow b) borrow_iff rfl (fun _ _ => rfl)

theorem checks : Checked goal vs ↔ Series.Inspect (Entry false) goal vs := by
  induction vs with
  | nil => exact ⟨fun _ => Series.inspect_empty,fun _ => .nil⟩
  | cons v vs ih =>
    rw [Series.inspect_cons,← passed_iff,← ih]
    exact ⟨fun | .cons first rest => ⟨first,rest⟩,fun ⟨first,rest⟩ => .cons first rest⟩

theorem checkList_iff : Series.Inspect (Entry true) goal vs ↔ checkList goal vs = true :=
  IteratorSchedule.all (one := fun v => (IteratorPass.passthrough v goal).isSome)
    entry_iff rfl (fun _ _ => rfl)

theorem all_forwarded (ok : Series.Inspect (Entry fixed) goal vs) :
    ∀ v ∈ vs, expect v goal = v := by
  intro v mem
  obtain ⟨_,called⟩ := Series.inspect_each.mp ok v mem
  exact (unchanged called).1

theorem inspect {W A : Type} {w : W} {actions : List A} {P Q : W → A → Prop}
    (less : ∀ {w x}, P w x → Q w x) (ok : Series.Inspect P w actions) :
    Series.Inspect Q w actions :=
  IteratorSchedule.project (fun h => ⟨less h.1,h.2⟩) ok

end JsProof.JSCert.Registered.IteratorBorrow
