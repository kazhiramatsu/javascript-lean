import FlowTypedRangeReturnShadow
import FlowTypedStorageReplay
import FlowTypedRangeFillWrites

/-! The copy relation admits different functions denoting identical
byte stores. Retain pointwise byte equality rather than identifying
the functions. Full fills consume the complete primitive write log. -/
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
open Flow.TypedRanges (Moves walk26 changed_iff)
open TypedStorage (Read read_iff restore restore_iff)
open TypedColumnPlans (writes writes_iff)
open Objects.Assign (indexKey)
open TypedFill (Same)
variable {obs : Observation}

def Produced (w : Witness) (le : Bool) (prior : History) (q : Command) (v : V) (mem : Bytes) :=
  Trace (expect (v = .object w.id)) () () () ∧
  match q with
  | .copyWithin c len =>
    ∃ pick src dst, Trace (restore pick prior) zeros () src ∧
      Moves (walk26 w.view c len) src dst ∧ Same dst mem
  | .fill x first len =>
    first = 0 ∧ ∃ log pick,
      Trace (writes w le 0 (List.replicate len x)) prior (List.replicate len x) log ∧
      Trace (restore pick log) zeros () mem

theorem produced_iff : Produced w le prior plan v mem ↔ Returned w le prior plan v mem := by
  unfold Produced
  rw [expect_iff]
  constructor
  · rintro ⟨rfl,ran⟩
    cases plan with
    | copyWithin c len =>
      obtain ⟨pick,src,dst,restored,moves,same⟩ := ran
      obtain ⟨ok,rfl⟩ := restore_iff.mp restored
      exact .copied ok (changed_iff.mpr ⟨dst,moves,same⟩)
    | fill x first len =>
      obtain ⟨rfl,log,pick,write,last⟩ := ran
      obtain ⟨ok,rfl⟩ := restore_iff.mp last
      exact .filled (writes_iff.mp write) ok
  · intro ok
    cases ok with
    | copied allowed changed =>
      obtain ⟨dest,moves,same⟩ := changed_iff.mp changed
      exact ⟨rfl,_,_,dest,restore_iff.mpr ⟨allowed,rfl⟩,moves,same⟩
    | filled written allowed =>
      exact ⟨rfl,rfl,_,_,writes_iff.mpr written,restore_iff.mpr ⟨allowed,rfl⟩⟩

def Cell (w : Witness) (le : Bool) (mem : Bytes) (n : Nat) (v : Datum) :=
  ∀ (S : Type) (fn : Objects.Calls S) (h : Heap S) (fuel : Nat),
    Read fn ⟨w,le,mem⟩ h (indexKey n) (.object w.id) fuel (.normal (.primitive v)) h

theorem cell_iff : Cell w le mem n x ↔ Seen w le mem n x :=
  ⟨fun ok S fn h fuel => read_iff.mp (ok S fn h fuel),
    fun ok S fn h fuel => read_iff.mpr (ok S fn h fuel)⟩

def ReadbackPlan (w : Witness) (le : Bool) (mem : Bytes) : Observation → Prop
  | .sameObject => True
  | .incremented _ _ a b => Cell w le mem 0 a ∧ Cell w le mem 1 b

theorem readback_iff : ReadbackPlan w le mem obs ↔ Readback w le mem obs := by
  cases obs with
  | sameObject => exact Iff.rfl
  | incremented => exact and_congr cell_iff cell_iff

def Finalized (r : Row) (k : Family) (w : Witness) :=
  ∃ plan t, Trace (issue k w.length r.request) (start r.expect.before) (.normal plan) t ∧
    Trace (expect (t.extra = r.expect.after)) () () () ∧
    ∀ le, ∃ log mem, Trace (writes w le 0 (r.data.values k)) [] (r.data.values k) log ∧
      Produced w le log plan (.object w.id) mem ∧ ReadbackPlan w le mem r.expect

theorem finalized_iff : Finalized r k w ↔ Final r k w :=
  exists_congr fun _ => exists_congr fun _ => and_congr issue_iff (and_congr expect_iff
    (forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr writes_iff (and_congr produced_iff readback_iff)))

end JsProof.Test262.TypedRangeReturnComposition
