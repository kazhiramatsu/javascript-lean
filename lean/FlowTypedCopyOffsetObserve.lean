import FlowTypedCopyOffsetTransfer
import FlowTypedStorageIndexed

/-! Compare both indexed views over one shared final byte store. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : TypedCopyOffset.Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open ResizeRanges (Both both_iff)
open Flow.TypedRanges (copy Moves)

def Observed (p : TypedCopyOffset.Program) (e : Element) (f : Factory)
    (le : Bool) (h t : Bytes) (c : Copy) :=
  Moves (copy (aliasView p e f).view c (size p)) h t ∧
  Both (aliasView p e f).view c (size p) h t ∧
  (aliasView p e f).length = some p.part.length ∧
  TypedStorage.Indexed (aliasView p e f) le t p.part ∧
  (base p e f).length = some p.full.length ∧
  TypedStorage.Indexed (base p e f) le t p.full

theorem observed_iff :
    Observed p e f le h t c ↔
      Objects.TypedArrays.Ranges.copy (aliasView p e f).view c (size p) h = t ∧
      TypedCopyOffset.ChangedBoth p e f le h t c := by
  constructor
  · rintro ⟨a,b,x,r,y,s⟩
    exact ⟨Flow.TypedRanges.copied.mp a,b.changed,shifted b,leading b,both_iff.mp b,
      x,TypedStorage.indexed_iff.mp r,y,TypedStorage.indexed_iff.mp s⟩
  · rintro ⟨a,b⟩
    exact ⟨Flow.TypedRanges.copied.mpr a,both_iff.mpr b.both,b.aliasLength,
      TypedStorage.indexed_iff.mpr b.aliasReads,b.sourceLength,
      TypedStorage.indexed_iff.mpr b.sourceReads⟩

end JsProof.Test262.TypedCopyOffsetComposition
