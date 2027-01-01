import FlowTypedFillPrepare

/-! Exact preparation at a specified byte function. A nonempty fill has
a final Stores relation, which accepts every pointwise-equal image. An
empty fill performs no writes and preserves the input function itself. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedFill
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes Span Stores)
open TypedArrayIndex (Filled Prepared Sample)
open TypedArrayFamily (Factory)
open DataViewFlow (Trace)
variable {s t u : Bytes} {w : Witness} {le : Bool} {i : Nat} {col : ByteConversions.Column}
  {sample : Sample} {kind : Element} {f : Factory}

theorem stored_image {span : Span} {word : Nat} (hit : Stores span word s t)
    (same : Same t u) : Stores span word s u :=
  ⟨fun j inside => (same _ _).symm.trans (hit.inside j inside),
    fun id pos outside => (same _ _).symm.trans (hit.outside id pos outside)⟩

theorem filled_image (ran : Filled w le i col s t) (same : Same t u)
    (empty : col = [] → u = t) : Filled w le i col s u := by
  induction ran with
  | nil => rw [empty rfl]; exact .nil
  | @cons _ _ _ _ _ _ tail _ encoded decoded store rest ih =>
    cases tail with
    | nil =>
      cases rest
      exact .cons encoded decoded (stored_image store same) .nil
    | cons => exact .cons encoded decoded store (ih same (by intro no; cases no))

def Initialized (sample : Sample) (kind : Element) (f : Factory) (le : Bool) (mem : Bytes) :=
  ∃ bytes, Trace (prepare sample kind f le) () bytes () ∧ Same bytes mem ∧
    (sample.cells = [] → mem = bytes)

theorem initialized_iff :
    Initialized sample kind f le t ↔ Prepared sample kind f le t := by
  constructor
  · rintro ⟨bytes,ran,same,empty⟩
    have ok := prepared ran
    exact ⟨ok.allocated,ok.length,filled_image ok.initialized same empty,ok.host,ok.isolated⟩
  · intro ready
    obtain ⟨bytes,ran,same⟩ := realize ready
    refine ⟨bytes,ran,same,?_⟩
    intro empty
    have canonical := (prepared ran).initialized
    have original := ready.initialized
    rw [empty] at original canonical
    cases original
    cases canonical
    rfl

end JsProof.Test262.TypedFill
