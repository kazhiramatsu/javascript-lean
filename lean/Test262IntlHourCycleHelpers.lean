import ObjectIntlHourCycleFields
import Test262IntlProbeRecordChange

/-!
A present cycle leads to two successive verifyProperty probes
on the same fresh object. The ordinary assignment, readback,
restoration and deletion for the first probe precede the second.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

open IntlProbeRecord (ProbeOK)
open IntlResolved (Tested)

def expected (c : Code) := [(ascii "hourCycle",clock c),(ascii "hour12",twelve c)]

theorem probes (c : Code) :
    ProbeOK (clock c) DataProbe.trial ∧ ProbeOK (twelve c) DataProbe.trial := by
  cases c <;> exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩

structure Inspected (tag : Text) (hc : Option Code) : Prop where
  observed : ∀ h : Classes.Store, h.node 0 = some {} →
    let t := h.allocate (fields tag hc)
    h.node h.nodes.length = none ∧ Seen tag hc t.2 h.nodes.length
  verifyBoth : ∀ c, hc = some c → ∀ h : Classes.Store,
    let t := h.allocate (fields tag hc)
    ∃ next, Tested h.nodes.length t.2 (expected c) next

theorem inspected (tag hc) : Inspected tag hc := by
  refine ⟨fun _ parent => seen _ _ parent,?_⟩
  intro c eq h
  subst hc
  obtain ⟨_,_,a,b⟩ := descriptors tag (some c)
  exact IntlProbeRecord.twice (Heap.node_allocate h (fields tag (some c))) a b
    (by decide) (probes c).1 (probes c).2

end JsProof.Test262.IntlHourCycle
