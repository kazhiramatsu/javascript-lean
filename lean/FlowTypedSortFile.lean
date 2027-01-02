import FlowTypedSortBatch

/-! Preserve nonempty batch and source-area constraints for identity,
explicit undefined and value comparisons. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortComposition
open TypedSort
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Admits Update History)
open TypedArrayStates (Layout target targetId)
open Objects.ArraySort (Keyer)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le via : Bool} {n : Nat} {l : Layout} {w : Witness}
  {c : Comparator} {key : Keyer} {xs ys : Column} {s t : Objects.DataViews.History} {r : TypedSort.Row}
open TypedAnswerComposition (each_iff)
variable {area : TypedSort.Area} {p : TypedSort.Program}

def Checked (area : TypedSort.Area) (p : TypedSort.Program) :=
  area = p.area ∧ p.batches.isEmpty = false ∧
    ∀ flags : Features, flags.immutable = false → ∀ half le b,
      b ∈ p.batches → BatchRun b flags half le

theorem checked_iff : Checked area p ↔ Passed area p := by
  constructor
  · rintro ⟨select,present,all⟩
    exact ⟨select,present,fun flags off half le => each_iff.mpr fun b hit =>
      batch_iff.mp (all flags off half le b hit)⟩
  · intro old
    exact ⟨old.selected,old.present,fun flags off half le b hit =>
      batch_iff.mpr (each_iff.mp (old.all flags off half le) b hit)⟩

def Pass (area : TypedSort.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedSort.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedSort.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSortComposition
