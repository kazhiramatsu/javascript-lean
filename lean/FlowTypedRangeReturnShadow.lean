import FlowTypedRangeReturnHook
import FlowTypedSetSlotsGetter

/-! A poisoned ordinary length property is independently installed
on three objects. Its accessor does throw in the control read. The
prototype links and inherited method addresses survive each edit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturnComposition
open TypedRangeReturn
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedRangeComposition (step step_iff select Found found_iff Across across_iff sequence_iff
  present present_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedRangeDetach (layout active)
open ByteConversions (Column)
open Objects.DataViews (Bytes History zeros Encoding)
variable {p : TypedRangeReturn.Program} {e : Element} {f : Factory} {n : Nat}
  {w : Witness} {le : Bool} {log prior : History} {mem : Bytes} {r : Row} {k : Family}
  {q : Request} {plan : Command} {x : Datum} {v : V}
open TypedCallbackLength (Shadow ownBase installed hypothetical observed concrete parent)
open TypedSetSlotsComposition (put put_iff)
open Objects.Assign (lengthKey)
open TypedIntrinsic (Read trace_iff)

def Installed (e : Element) (d : Shadow) (cfg : Bool) :=
  Trace (put lengthKey (d.fields 0 cfg)) (ownBase e) () (installed e d cfg) ∧
  Read d.get (hypothetical e d cfg) 0 lengthKey 1
    (observed (hypothetical e d cfg) d).1 (observed (hypothetical e d cfg) d).2

theorem installed_iff {d : Shadow} {cfg : Bool} :
    Installed e d cfg ↔ TypedCallbackLength.Installation e d cfg := by
  rw [Installed,put_iff,trace_iff]
  exact ⟨fun ⟨wrote,control⟩ => ⟨TypedCallbackLength.ordinary,wrote,control,
      fun m => (TypedCallbackLength.preserves m wrote).2.1⟩,
    fun ok => ⟨ok.applied,ok.control⟩⟩

def Protected (e : Element) :=
  Installed e .poisoned false ∧
  (∃ t, Trace (put lengthKey (Shadow.poisoned.fields 1)) (concrete e) () t) ∧
  ∃ t, Trace (put lengthKey (Shadow.poisoned.fields 2)) parent () t

theorem protected_iff : Protected e ↔ Poisoned e := by
  constructor
  · rintro ⟨init,⟨t,first⟩,u,last⟩
    have target := installed_iff.mp init
    exact ⟨target,stable target.applied,⟨t,put_iff.mp first,stable (put_iff.mp first)⟩,
      ⟨u,put_iff.mp last,stable (put_iff.mp last)⟩⟩
  · intro ok
    obtain ⟨t,first,_⟩ := ok.ctor
    obtain ⟨u,last,_⟩ := ok.base
    exact ⟨installed_iff.mpr ok.own,⟨t,put_iff.mpr first⟩,u,put_iff.mpr last⟩

end JsProof.Test262.TypedRangeReturnComposition
