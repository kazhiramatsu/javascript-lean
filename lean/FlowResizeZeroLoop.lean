import FlowResizeZeroHistory
import FlowTypedGetterView

/-! Start with the full auto-length receiver, visit the inclusive
interval, and recover the final byte length and maximum from the last
iteration. At least one iteration occurs even for an initial length of zero. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeZero
open TypedRABZero (Choice source which)
open TypedSpecies (Memory sourceBuffer resultId selection)
open TypedSpeciesComposition (fire dispatches)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e k : Element} {le own : Bool} {n i x : Nat} {c : Choice}
  {b t : Block} {h u : Bytes}
open TypedRABZero (input initial Ready)
open TypedGetterComposition (Metadata width_iff name_iff)
open TypedArrayBrands (number string)
open TypedRegionComposition (construct construct_iff)
variable {it : TypedRABZero.Iteration}

theorem finish (h : Walk e k c le n x i b t) (last : b.size = 0 ∧ b.maximum = n*e.bytes) :
    t.size = 0 ∧ t.maximum = n*e.bytes := by
  induction h with
  | done => exact last
  | next one _ ih => exact ih ⟨(written_iff.mp one.writes).size,one.writes.capacity⟩

theorem final_state (h : Walk e k c le n x 0 b t) : t.size = 0 ∧ t.maximum = n*e.bytes := by
  cases h with
  | done gt => exact (Nat.not_lt_zero _ gt).elim
  | next one more => exact finish more ⟨(written_iff.mp one.writes).size,one.writes.capacity⟩

def auto (e : Element) (n : Nat) := construct (input e n) 0 ⟨.done (.ok 0),none⟩

theorem auto_iff : Trace (auto e n) () (.ok (source e n)) () ↔
    Objects.TypedArrays.Region.Constructed (input e n) 0 () (.ok (source e n),()) :=
  construct_iff (p:=input e n) (x:=⟨.done (.ok 0),none⟩) ⟨fun _ => rfl,trivial⟩

structure Loop (own : Bool) (n : Nat) (it : TypedRABZero.Iteration)
    (le : Bool) (e k : Element) : Prop where
  clause : Ready it
  target : own = false → k = e
  sourceName : Metadata e "name" (string e.name)
  targetName : Metadata k "name" (string k.name)
  width : Metadata e "BYTES_PER_ELEMENT" (number e.bytes)
  bytes : TypedGetter.Exact (n*e.bytes)
  created : Trace (auto e n) () (.ok (source e n)) ()
  property : (which own e k).own = own
  ctor : Applied (which own e k)
  throughEnd : ∃ t, Walk e k (which own e k) le n it.fill 0 (initial e n) t

theorem loop_iff : Loop own n it le e k ↔ TypedRABZero.Loop own n it le e k := by
  constructor
  · intro h
    obtain ⟨t,run⟩ := h.throughEnd
    exact ⟨h.clause,h.target,name_iff.mp h.sourceName,name_iff.mp h.targetName,
      width_iff.mp h.width,h.bytes,auto_iff.mp h.created,h.property,applied_iff.mp h.ctor,
      ⟨t,walk_iff.mp run,final_state run⟩⟩
  · intro h
    obtain ⟨t,run,_⟩ := h.throughEnd
    exact ⟨h.clause,h.target,name_iff.mpr h.sourceName,name_iff.mpr h.targetName,
      width_iff.mpr h.width,h.bytes,auto_iff.mpr h.auto,h.property,applied_iff.mpr h.ctor,
      ⟨t,walk_iff.mpr run⟩⟩

end JsProof.Test262.ResizeZero
