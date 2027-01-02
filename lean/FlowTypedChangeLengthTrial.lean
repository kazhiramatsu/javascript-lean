import FlowTypedChangeLengthRead
import FlowTypedChangeFile
import FlowTypedStorageGetter
import FlowTypedRangeReturnShadow

/-! Shadowing the ordinary length property does not change the
receiver's internal length. Use one acquired snapshot for both
method invocations in the second group. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLengthComposition
open TypedChangeLength
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element)
open GeneratorMeta (num)
open Flow.Linear (Code)
variable {e : Element} {f : Factory} {le : Bool}
  {n k : Nat} {r : TypedChange.Row} {op : TypedChange.Action}
open TypedCallbackLength (ownBase installed)
open TypedRangeReturnComposition (Installed installed_iff)
open TypedChangeComposition (Run Evaluated evaluated_iff Finished finished_iff)
open TypedAnswerComposition (Input made_iff)
open TypedCtorNewComposition (acquire)
open TypedSpeciesDefault (fresh)

def OwnLength (op : TypedChange.Action) (e : Element) (k : Nat) :=
  Installed e (.data k) false ∧ Preserves op (ownBase e) (installed e (.data k) false)

theorem own_iff : OwnLength op e k ↔ Own op e k := by
  rw [OwnLength,installed_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨h.defined,h.frame⟩⟩

def Sized (r : TypedChange.Row) (e : Element) :=
  let m := r.origin.cells.length
  TypedStorage.Returned ⟨e,0,some m⟩ (.live (m*e.bytes)) .length (num 3) ∧
    (fresh e m).length = some 3 ∧ r.expected.length = 3

theorem sized_iff : Sized r e ↔ Output r e :=
  and_congr TypedStorage.returned_iff Iff.rfl

def Details (r : TypedChange.Row) (le : Bool) (k : Nat) (f : Factory) (e : Element) :=
  OwnLength r.op e k ∧ Run r le f e ∧ Sized r e

theorem trial_iff :
    (DataViewFlow.Trace (acquire e r.origin.source) () () () ∧ Details r le k f e) ↔
      First r e f le k :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨own_iff.mp b,evaluated_iff.mp ⟨a,c⟩,sized_iff.mp d⟩,
    fun ok => ⟨(evaluated_iff.mpr ok.method).1,own_iff.mpr ok.alter,
      (evaluated_iff.mpr ok.method).2,sized_iff.mpr ok.output⟩⟩

def Twice (r : TypedChange.Row) (e : Element) (le : Bool) :=
  let s := r.origin.source.sample e
  DataViewFlow.Trace (acquire e r.origin.source) () () () ∧ ∃ mem,
    Input r.origin.source e .passthrough le mem ∧
    TypedStorage.Image (s.snapshot e .passthrough le mem) r.origin.cells ∧
    Finished r (s.snapshot e .passthrough le mem) ∧
    Finished r (s.snapshot e .passthrough le mem)

theorem twice_iff : Twice r e le ↔ Same r e le := by
  constructor
  · rintro ⟨get,mem,input,img,a,b⟩
    exact ⟨mem,made_iff.mp ⟨get,input⟩,TypedStorage.image_iff.mp img,
      finished_iff.mp a,finished_iff.mp b⟩
  · rintro ⟨mem,made,img,a,b⟩
    obtain ⟨get,input⟩ := made_iff.mpr made
    exact ⟨get,mem,input,TypedStorage.image_iff.mpr img,finished_iff.mpr a,finished_iff.mpr b⟩

end JsProof.Test262.TypedChangeLengthComposition
