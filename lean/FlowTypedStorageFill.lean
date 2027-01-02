import FlowTypedFillUnits

/-! Realize the relational byte writes by a linear fill, retaining
pointwise equality of all memory, including every untouched buffer.
Empty inputs require literal equality since there is no final store. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedStorage
open Objects.TypedArrays (Witness)
open Objects.DataViews (Bytes Stores)
open TypedArrayIndex (Filled region)
open DataViewFlow (Trace)
open TypedFill (Same fill)
open ByteConversions (Column)
variable {s t u : Bytes} {w : Witness} {le : Bool} {i : Nat} {xs : Column}

theorem replace_final (done : Filled w le i xs s u)
    (equal : Same u t) (empty : xs = [] → u = t) : Filled w le i xs s t := by
  induction done with
  | nil => rw [←empty rfl]; exact .nil
  | @cons x word _ j h k tail last encoded decoded stored more ih =>
    cases tail with
    | nil =>
      cases more
      have store : Stores (region w le j) word h t :=
        ⟨fun n v => (equal _ _).symm.trans (stored.inside n v),
          fun id n out => (equal id n).symm.trans (stored.outside id n out)⟩
      exact .cons encoded decoded store .nil
    | cons y ys => exact .cons encoded decoded stored (ih equal (fun no => by cases no))

def Written (w : Witness) (le : Bool) (i : Nat) (xs : Column) (s t : Bytes) :=
  ∃ u, Trace (fill w le i xs) s () u ∧ Same u t ∧ (xs = [] → u = t)

theorem written_iff : Written w le i xs s t ↔ Filled w le i xs s t := by
  constructor
  · rintro ⟨_,run,same,empty⟩
    exact replace_final (TypedFill.filled run) same empty
  · intro ok
    obtain ⟨v,run,same⟩ := TypedFill.canonical ok
    refine ⟨v,run,same,?_⟩
    rintro rfl
    cases ok
    cases Flow.VM.execution_iff.mp run
    rfl

end JsProof.Test262.TypedStorage
