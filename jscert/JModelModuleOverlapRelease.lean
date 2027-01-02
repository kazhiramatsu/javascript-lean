import JModelModuleTraversalVisit
import JModelModuleGather
import Test262ModuleOverlapRelease

/-!
The middle request can finish while two parents remain suspended.
Build the four DFS stages, then release the parents of the common gate.
The graph order selects the two logging effects even if equal inputs
give different successful choices of fuel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OverlapRelease
open Test262 Test262.ModuleOverlap
open TraversalVisit (Walk walk_iff)

variable {p : ModuleOverlap.Program} {l : Layout} {s : Stages} {t : ModuleAncestors.State}

def Passes (p : ModuleOverlap.Program) (s : Stages) :=
  Walk p.code {} [.visit p.name] s.entry ∧
  Walk p.code (ModuleOverlap.next s.entry) [.visit p.root.left] s.left ∧
  Walk p.code (ModuleOverlap.next s.left) [.visit p.root.middle] s.middle ∧
  Walk p.code (retire s.middle p.root.middle) [.visit p.root.right] s.right

theorem passes_iff : Passes p s ↔ Traversals p s := by
  simp only [Passes,walk_iff]
  constructor
  · rintro ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩
  · intro h; exact ⟨h.entry,h.began,h.intervening,h.attached⟩

theorem entered_iff : Passes p s ∧ entered p l s = true ↔ Progress p l s := by
  constructor
  · rintro ⟨walk,h⟩; exact progressed (passes_iff.mp walk) h
  · intro h
    refine ⟨passes_iff.mpr h.steps,?_⟩
    simp only [entered,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.closed.1,h.closed.2.1⟩,h.closed.2.2⟩,h.allVisited⟩,
      h.setup⟩,h.gate⟩,h.pause⟩,h.signal⟩,h.start⟩,h.ranks⟩,h.waiting⟩,h.ongoing⟩,h.holds⟩,
      h.preserved⟩,h.later⟩,h.both⟩

def Awakened (p : ModuleOverlap.Program) (l : Layout) (s : Stages) (t : ModuleAncestors.State) :=
  (Passes p s ∧ entered p l s = true) ∧
  ModuleGather.Completion (graph p s) s.right.waiting ((graph p s).parents l.gate) t ∧
  ready p l s t = true

theorem awakened_iff : Awakened p l s t ↔ Released p l s t := by
  rw [Awakened,entered_iff,ModuleGather.completion_iff,ready,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨a,b,c⟩
  · intro h; exact ⟨h.ranks,h.step,h.counts⟩

theorem every_log (h : Awakened p l s t) (links : Linked p l)
    (expect : p.root.expected = [.text l.first,.text l.second]) {v u}
    (walk : Passes p v) (step : ModuleGather.Completion (graph p v) v.right.waiting
      ((graph p v).parents l.gate) u) :
    events p (ModuleAncestors.sequence (graph p v) u) = some {entries := some p.root.expected} := by
  rw [(awakened_iff.mp h).all_turns (passes_iff.mp walk) (ModuleGather.completion_iff.mp step),expect]
  exact links.effects

end JsProof.JSCert.Registered.OverlapRelease
