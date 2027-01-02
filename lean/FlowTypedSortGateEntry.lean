import FlowTypedSortGateAbort
import FlowTypedChangeLookup
import FlowTypedSetStoreHistory
import FlowTypedAnswerBatch

/-! Invoke the actual method and its comparator entry. Rejecting a
noncallable comparator precedes the receiver check, so even a detached
receiver cannot mask the comparator failure. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGateComposition
open TypedSortGate
open TypedArrayFamily (Factory Features)
open Objects.TypedArrays (Element Capacity)
open TypedArrayStates (Layout target)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {e : Element} {f : Factory} {le copy : Bool} {l : Layout} {c : Capacity}
  {n : Nat} {xs : Column} {x : Candidate} {p : TypedSortGate.Program}
open TypedChangeComposition (inherited_iff Continue continue_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayBrandComposition (send send_iff method method_iff)
open TypedAnswerComposition (each_iff)
variable {items : List Candidate} {after : TypedArrayBrands.Store}

def reject (copy : Bool) (x : Candidate) :=
  assertResult (send .direct (.object (entry copy).id) target [x.value]) (.fail .comparator)

def LookedUp (l : Layout) (c : Capacity) (copy : Bool) (x : Candidate) :=
  TypedChangeComposition.Inherited (name copy) (entry copy).id l ∧
  Trace (method target [x.value] .comparator) (l.store c) (.fail .comparator) (l.store c)

theorem reject_iff : Trace (reject copy x) (l.store c) () after ↔
    TypedArrayBrands.call (l.store c) (.object (entry copy).id) target [x.value] =
    some (.fail .comparator) ∧ after = l.store c := assert_iff.trans send_iff

theorem priority (l : Layout) (c : Capacity) (bad : x.reject = true) (v : Objects.Value) :
    Trace (method v [x.value] .comparator) (l.store c) (.fail .comparator) (l.store c) :=
  method_iff.mpr ⟨cannot_mask l c bad v,rfl⟩

theorem checked_iff : (Trace (reject copy x) (l.store c) () (l.store c) ∧
    LookedUp l c copy x) ↔ TypedSortGate.Checked l c copy x := by
  rw [reject_iff,and_iff_left rfl,LookedUp,inherited_iff,method_iff,and_iff_left rfl]
  exact ⟨fun ⟨error,get,bad⟩ => ⟨⟨get,error.trans bad.symm⟩,error⟩,
    fun ⟨⟨get,eq⟩,bad⟩ => ⟨bad,get,eq.symm.trans bad⟩⟩

def Rejected (l : Layout) (c : Capacity) (copy : Bool) (items : List Candidate) :=
  Trace (Flow.Series.compile (reject copy) items) (l.store c) () (l.store c) ∧
    ∀ x ∈ items, LookedUp l c copy x

theorem rejected_iff : Rejected l c copy items ↔
    TypedSpan.Every (TypedSortGate.Checked l c copy) items := by
  induction items with
  | nil =>
    rw [each_iff]
    exact ⟨fun _ x h => (nomatch h),fun _ => ⟨.refl,fun x h => nomatch h⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨ran,get⟩
      obtain ⟨mid,first,last⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp ran)
      obtain rfl := (reject_iff.mp (Flow.VM.execution_iff.mpr first)).2
      apply each_iff.mpr
      intro x hit
      cases hit with
      | head => exact checked_iff.mp ⟨Flow.VM.execution_iff.mpr first,get _ (.head _)⟩
      | tail _ m => exact each_iff.mp (ih.mp
          ⟨Flow.VM.execution_iff.mpr last,fun y h => get y (.tail _ h)⟩) x m
    · intro all
      have one := checked_iff.mpr (each_iff.mp all _ (.head _))
      have tail := ih.mpr (each_iff.mpr fun a h => each_iff.mp all a (.tail _ h))
      exact ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp one.1,
        Flow.VM.execution_iff.mp tail.1⟩),fun a h => (checked_iff.mpr (each_iff.mp all a h)).2⟩

def Allowed (l : Layout) (c : Capacity) :=
  TypedChangeComposition.Inherited (name true) (entry true).id l ∧
    Continue (l.store c) (entry true) [Candidate.function.value]

theorem allowed_iff : Allowed l c ↔
    Inherited l c true .function ∧
      TypedArrayBrands.call (l.store c) (.object (entry true).id) target
        [Candidate.function.value] = none := by
  rw [Allowed,inherited_iff,continue_iff]
  exact ⟨fun ⟨get,eq,ok⟩ => ⟨⟨get,eq⟩,eq.trans ok⟩,
    fun ⟨⟨get,eq⟩,ok⟩ => ⟨get,eq,eq.symm.trans ok⟩⟩

end JsProof.Test262.TypedSortGateComposition
