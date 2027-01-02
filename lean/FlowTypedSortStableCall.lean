import FlowTypedSortStableComparator
import FlowTypedSortBatch

/-! Preserve the endianness, the input storage and every admitted
readback of the result. The opening gate's callable witness supplies
the method shape. Actual comparisons run the arithmetic above. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStableComposition
open Flow.Linear (Code effect machine fetch sequence require)
open Flow (Runs)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedSortStable
open TypedSortStable.SourceArray (ascending descending)
open DataViewFlow (Trace)
variable {n : Nat} {xs ys : List Nat} {e : Element} {f : Factory} {le : Bool}

open Objects.TypedArrays (Witness)
open Objects.DataViews (Admits History)
open TypedColumn (witness input)
open TypedSortComposition (Opened validate create create_iff Arranged arranged_iff)
open TypedCtorNewComposition (array array_iff)
open TypedSort (snap)
open Objects.TypedArrays.NatSort (key)

def inspect (w : Witness) (le : Bool) (column : ByteConversions.Column) (t : Objects.DataViews.History) :=
  ∀ pick, Admits pick t → TypedStorage.Image (snap w le t pick) column

theorem inspect_iff {w : Witness} {column : ByteConversions.Column} {t : Objects.DataViews.History} :
    inspect w le column t ↔ ∀ pick, Admits pick t → TypedWith.Image (snap w le t pick) column :=
  ⟨fun h p a => TypedStorage.image_iff.mp (h p a),
    fun h p a => TypedStorage.image_iff.mpr (h p a)⟩

def gate (xs : List Nat) (e : Element) (f : Factory) :=
  let req := ((input true (xs.map cell)).sample e).request
  validate (req.layout e f) (req.capacity e)

def Checks (xs ys : List Nat) (e : Element) (f : Factory) (le : Bool) :=
  let source := xs.map cell
  let output := ys.map cell
  let req := ((input true source).sample e).request
  let w := witness true source e f
  Opened .zero (req.layout e f) (req.capacity e) ∧
  w.id = TypedArrayStates.targetId ∧
  Flow.GradedSort.Stable false grade xs ys compare ∧
  ∃ s t, Trace (create true source e f le) () (source,s) () ∧
    Arranged w le (key grade) source output s t (.normal (.object w.id)) ∧
    inspect w le output t ∧ Trace (array output) () () ()

theorem checks_iff : Checks xs ys e f le ↔ Call xs ys e f le := by
  unfold Checks Call
  dsimp only
  rw [TypedSortComposition.opened_iff,Flow.GradedSort.stable_iff comparator]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun _ => exists_congr fun _ => ?_)))
  rw [create_iff,arranged_iff,and_iff_left rfl,inspect_iff,array_iff]

theorem invocation_iff :
    (Trace (gate xs e f) () () () ∧ Checks xs ys e f le) ↔ Call xs ys e f le := by
  constructor
  · exact fun h => checks_iff.mp h.2
  · intro old
    have run := checks_iff.mpr old
    exact ⟨TypedSetStoreComposition.assert_iff.mpr run.1.2.2.2,run⟩

end JsProof.Test262.TypedSortStableComposition
