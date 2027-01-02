import FlowTypedInPlaceLengthBody
import FlowTypedTransferDirect
import FlowTypedAnswerBatch

/-! Visit exactly the passthrough roster and retain the descriptor
frames for the two prototypes and the instance. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLengthComposition
open TypedInPlaceLength
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Witness)
open Objects.Assign (lengthKey)
open TypedArrayStates (target)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open GeneratorMeta (num)
open ByteConversions (Column)
open DataViewFlow (Trace)
open Flow.Linear (Code)
variable {e : Element} {w : Witness} {le : Bool} {area : TypedInPlaceLength.Area}
  {s t : Objects.DataViews.History} {xs : Column} {a b i n : Nat} {p : TypedInPlaceLength.Program}
open TypedSetSlotsComposition (put)
open Flow.Linear (isolate isolate_iff)
open TypedTransferPlans (Direct direct_iff)
open TypedAnswerComposition (each_iff)
variable {f : Factory}

def prepare (_ : Factory) (e : Element) : Code Unit Unit :=
  (isolate parent (put lengthKey (Shadow.counted.fields 2))).bind fun _ =>
  (isolate (concrete e) (put lengthKey (Shadow.counted.fields 1))).bind fun _ =>
  (isolate (ownBase e) (put lengthKey (Shadow.counted.fields 0))).bind fun _ => .done ()

theorem prepared (h : Staged area e) : Trace (prepare f e) () () () := by
  obtain ⟨⟨x,top,_⟩,⟨y,mid,_⟩,⟨last,_⟩,_⟩ := h
  exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
    ⟨((),x),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp top,rfl⟩,Flow.Runs.bind_iff.mpr
    ⟨((),y),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp mid,rfl⟩,Flow.Runs.bind_iff.mpr
    ⟨((),_),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp last,rfl⟩,.done⟩⟩⟩)

def Details (area : TypedInPlaceLength.Area) (p : TypedInPlaceLength.Program)
    (le : Bool) (_ : Factory) (e : Element) := Staged area e ∧ Runs p le e area

theorem visit_iff : (Trace (prepare f e) () () () ∧ Details area p le f e) ↔
    Installed area e ∧ Done p.xs e le p.count area :=
  ⟨fun ⟨_,a,b⟩ => ⟨staged_iff.mp a,runs_iff.mp b⟩,
   fun ⟨a,b⟩ => ⟨prepared (staged_iff.mpr a),staged_iff.mpr a,runs_iff.mpr b⟩⟩

def Checked (area : TypedInPlaceLength.Area) (p : TypedInPlaceLength.Program) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧ p.count = 0 ∧
  ∀ flags : Features, ∀ half le,
    Direct prepare (Details area p le) (p.family.elements half) flags.direct

theorem checked_iff : Checked area p ↔ Passed area p := by
  constructor
  · rintro ⟨order,hits,all⟩
    refine ⟨order,hits,fun flags half le => each_iff.mpr ?_⟩
    intro g mem
    have eq : g = .passthrough := by
      rw [order flags] at mem
      exact List.mem_singleton.mp mem
    exact ⟨eq,(direct_iff (ok:=fun _ e => Installed area e ∧ Done p.xs e le p.count area)
      (fun _ _ => visit_iff)).mp (all flags half le) g mem⟩
  · intro old
    refine ⟨old.factory,old.observed,?_⟩
    intro flags half le
    exact (direct_iff (ok:=fun _ e => Installed area e ∧ Done p.xs e le p.count area)
      (fun _ _ => visit_iff)).mpr (fun g hit =>
        (each_iff.mp (old.executions flags half le) g hit).2)

def Pass (area : TypedInPlaceLength.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedInPlaceLength.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedInPlaceLength.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInPlaceLengthComposition
