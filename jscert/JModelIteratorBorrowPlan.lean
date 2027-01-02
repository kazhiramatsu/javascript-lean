import JModelIteratorBorrowSuite
import JModelIteratorDenseDomain

/-!
Use the dense array iteration VM before every per-value assertion. Each plan retains the array iteration state and all individual call traces.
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
open IteratorDense (enumerate enumerate_iff enumerate_checked)
open IteratorPass (entries Verified)

def Plan (fixed : Bool) : IteratorPass.Program → Prop
  | .borrow b groups => Series.Inspect (Group fixed) b groups
  | .each items goal => ∃ vs, (∃ z, Ends (enumerate items) IteratorPass.empty vs z) ∧
      Series.Inspect (Entry fixed) goal vs

theorem original_iff : Verified p ↔ Plan false p := by
  cases p with
  | borrow => exact groups
  | each => exact exists_congr fun _ => and_congr enumerate_iff.symm checks

theorem check_iff : Plan true p ↔ IteratorPass.check p = true := by
  cases p with
  | borrow => exact borrows_iff
  | each items goal =>
    constructor
    · rintro ⟨vs,generated,all⟩
      rw [IteratorPass.check,enumerate_checked.mp generated]
      exact checkList_iff.mp all
    · intro ok
      cases got : entries items with
      | none => rw [IteratorPass.check,got] at ok; cases ok
      | some vs =>
        rw [IteratorPass.check,got] at ok
        exact ⟨vs,enumerate_checked.mpr got,checkList_iff.mpr ok⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  cases p with
  | borrow => exact inspect ordinary ok
  | each =>
    obtain ⟨vs,ran,checks⟩ := ok
    exact ⟨vs,ran,inspect ordinary_entry checks⟩

theorem identity (ok : Plan fixed (.each items goal)) (got : entries items = some vs) :
    ∀ v ∈ vs, IteratorPass.expect v goal = v := by
  obtain ⟨us,ran,checked⟩ := ok
  cases Option.some.inj ((enumerate_checked.mp ran).symm.trans got)
  exact all_forwarded checked

end JsProof.JSCert.Registered.IteratorBorrow
