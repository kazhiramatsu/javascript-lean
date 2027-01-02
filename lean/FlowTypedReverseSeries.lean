import FlowTypedReverseIdentity

/-! Composition over a single backing history. The constructors are
visited in order with no reset at the join between two runs. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverseComposition
open TypedReverse
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open TypedArrayStates (bufferId targetId secondId)
open TypedArrayBrands (number)
open ByteConversions (Column atIndex)
open TypedSwapComposition (Reversed reversed_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {w : Witness} {le : Bool} {i id n m : Nat}
  {s t : Objects.DataViews.History} {len : Option Nat} {xs : Column}
  {q : TypedReverse.Plan} {p : Turn} {long : Bool} {es : List Element}

abbrev Step := Element → Objects.DataViews.History → Objects.DataViews.History → Prop

def Sequence (visit : Step) : List Element →
    Objects.DataViews.History → Objects.DataViews.History → Prop
  | [],s,t => s = t
  | e::es,s,t => ∃ u, visit e s u ∧ Sequence visit es u t

theorem append {visit : Step} {more : List Element} :
    Sequence visit (es ++ more) s t ↔
      ∃ u, Sequence visit es s u ∧ Sequence visit more u t := by
  induction es generalizing s with
  | nil =>
    rw [List.nil_append]
    exact ⟨fun h => ⟨s,rfl,h⟩,by rintro ⟨_,eq,h⟩; cases eq; exact h⟩
  | cons x xs ih =>
    rw [List.cons_append,Sequence]
    constructor
    · rintro ⟨_,first,last⟩
      obtain ⟨u,a,b⟩ := ih.mp last
      exact ⟨u,⟨_,first,a⟩,b⟩
    · rintro ⟨u,⟨_,first,last⟩,b⟩
      exact ⟨_,first,ih.mpr ⟨u,last,b⟩⟩

theorem chain_iff : Sequence (fun e => Coupling q e le) es s t ↔ Chain q le es s t := by
  induction es generalizing s with
  | nil =>
    rw [Sequence]
    exact ⟨by rintro rfl; exact .nil,fun h => by cases h; rfl⟩
  | cons _ _ ih =>
    rw [Sequence]
    constructor
    · rintro ⟨_,first,last⟩; exact .cons (coupling_iff.mp first) (ih.mp last)
    · intro h; cases h with | cons a b => exact ⟨_,coupling_iff.mpr a,ih.mpr b⟩

def Reusing (le : Bool) (es : List Element) (s t : Objects.DataViews.History) :=
  Trace (Flow.Series.compile (run le) es) s () t ∧ Sequence (fun e => Views e le) es s t

theorem reusing_iff : Reusing le es s t ↔ Reused le es s t := by
  induction es generalizing s with
  | nil =>
    constructor
    · rintro ⟨_,eq⟩; cases eq; exact .nil
    · intro old; cases old; exact ⟨.refl,rfl⟩
  | cons _ _ ih =>
    constructor
    · rintro ⟨trace,u,first,last⟩
      obtain ⟨mid,a,b⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp trace)
      obtain rfl := (Flow.Runs.deterministic a (Flow.VM.execution_iff.mp (single first))).2
      exact .step (views_iff.mp first) (ih.mp ⟨Flow.VM.execution_iff.mpr b,last⟩)
    · intro old
      cases old with
      | step a b =>
        have first := views_iff.mpr a
        obtain ⟨tail,last⟩ := ih.mpr b
        exact ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨_,
          Flow.VM.execution_iff.mp (single first),Flow.VM.execution_iff.mp tail⟩),_,first,last⟩

end JsProof.Test262.TypedReverseComposition
