import JModelIteratorBorrowPlan

/-!
This separate accessor example concerns method lookup in isolation. It does not assert that the fixed class factory can manufacture the example.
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
open IteratorFrom (fn property)
open IteratorPass (captured)

def getter : IteratorLive.State :=
  let cells : Memory :=
    ⟨{properties := [(property .next,.accessor (some 1) none false true)]} ::
      List.replicate (fn .next+1) IteratorShape.ordinaryFunction,⟨.suspendedStart,{}⟩⟩
  ⟨⟨cells,0,[(1,captured (.object (fn .next)))]⟩,⟨0,none⟩⟩

theorem lookup_only : Access false getter .next ∧ ¬ Access true getter .next := by
  constructor
  · exact IteratorObserved.property_iff.mpr (Objects.get_iff.mpr rfl)
  · intro checked
    have hit : none = some (.object (fn .next) : V) := IteratorObserved.data_iff.mp checked
    cases hit

end JsProof.JSCert.Registered.IteratorBorrow
