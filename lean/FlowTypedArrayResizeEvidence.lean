import FlowTypedArrayResizeHistory

/-!
The source fragment models a zero-initialized view. Under that
hypothesis every normal read is in bounds and returns the element
kind's zero. Frame preservation and refusal are stated separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


structure Evidence (s : Setup) (k : Element) (le : Bool) (a : State) (ev : Event) : Prop where
  read : ∀ work, ev.outcome = .normal work → ∀ i, i < s.count →
    (span s k le i).start + (format k).width ≤ ev.extent.bytes ∧
    (format k).decode ((span s k le i).read (ev.copied a.extent a.bytes)) = zeroValue k
  write : ∀ i ∈ ev.outcome.writes.targets s.count, i < s.count ∧
    (span s k le i).start + (format k).width ≤ ev.extent.bytes ∧
    (format k).encode (zeroValue k) = some (0,false)
  short : ev.extent.bytes < s.endByte k →
    ev.outcome = .bounds ∧ ev.outcome.writes.targets s.count = []
  refused : ev.success = false → ev.extent = a.extent ∧
    ∀ id i, ev.copied a.extent a.bytes id i = a.bytes id i
  zero : ZeroBlock (advance s k le a ev).bytes

theorem evidence (source : ZeroBlock a.bytes)
    (ok : Occurs s k a.extent item resources ev) (le : Bool) : Evidence s k le a ev := by
  refine ⟨fun _ normal _ i => ok.read source normal i le,
    fun _ m => ok.write m le,ok.validation_first,?_,preserved _ _ _ _ _ source⟩
  intro failed
  exact ⟨ok.unchanged failed,fun id i => by
    rw [Event.copied,reallocate]
    exact ite_eq_right (fun h => Bool.noConfusion (h.1.symm.trans failed))⟩

theorem phases_safe (ok : p.valid = true) {initial : Bytes} (zero : ZeroBlock initial)
    (run : Trace (phases fb p k le r) (start p.setup k initial) h t) :
    let a := start p.setup k initial
    let b := advance p.setup k le a h.first
    let c := advance p.setup k le b h.second
    Evidence p.setup k le a h.first ∧ Evidence p.setup k le b h.second ∧
    Evidence p.setup k le c h.last ∧ ZeroBlock t.bytes := by
  obtain ⟨events,rfl⟩ := (phases_iff ok).mp run
  have one := evidence (a:=start p.setup k initial) zero events.first le
  have two := evidence one.zero events.second le
  have three := evidence two.zero events.last le
  exact ⟨one,two,three,three.zero⟩

theorem unrelated (ok : p.valid = true) {initial : Bytes}
    (run : Trace (phases fb p k le r) (start p.setup k initial) h t)
    {id : ObjectId} (other : id ≠ bufferId) (i : Nat) : t.bytes id i = initial id i := by
  obtain ⟨_,rfl⟩ := (phases_iff ok).mp run
  exact h.unrelated _ _ _ _ other i

end JsProof.Test262.TypedArrayResizeComposition
