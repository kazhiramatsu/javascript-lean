import Test262VariableGlobalStable
import ObjectForInTotal

/-!
Lift any terminating still walk to the live assignments. This supplies an existential execution on arbitrary well-linked, acyclic ordinary global graphs, including additional harness globals, with no assumption that the chosen key is last.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.VariableGlobal
open Objects
open Values (Text)
open Objects.ForIn (Walk still start step step_iff)
open GeneratorMeta (Store unpack repack)

def Ready (h : Store) :=
  ∃ g, h.node 0 = some g ∧ writable g cursor = true ∧ writable g marker = true

theorem ready_next {g} (markerExists : writable g marker = true) (x k) :
    writable (changed x k g) cursor = true ∧ writable (changed x k g) marker = true := by
  obtain ⟨v,h⟩ := writable_iff.mp markerExists
  rw [changed]
  dsimp only
  split
  · constructor
    · apply writable_iff.mpr
      rw [Object.own_put_other _ (show cursor ≠ marker from by decide)]
      exact ⟨_,Object.own_put ..⟩
    · exact writable_iff.mpr ⟨_,Object.own_put ..⟩
  · exact ⟨writable_iff.mpr ⟨_,Object.own_put ..⟩,writable_iff.mpr
      ⟨v,(Object.own_put_other _ (show marker ≠ cursor from by decide) _).trans h⟩⟩

theorem next {h} (ok : Ready h) (x k) : ∃ u, visit x k h = some u ∧ Ready u := by
  obtain ⟨g,node,left,right⟩ := ok
  have allowed : guard (writable g cursor && writable g marker) = some () := by
    rw [left,right]; rfl
  exact ⟨_,repack node (repack allowed rfl),_,Heap.node_setNode node _,
    ready_next right x k⟩

theorem live_view {s : Store} {c ks t} (loop : Walk still s c ks t) (x) {h}
    (ready : Ready h) (same : ∀ q, step h q = step s q) :
    ∃ u, Walk (visit x) h c ks u ∧ Ready u := by
  induction loop generalizing h with
  | done finish =>
    exact ⟨h,.done (step_iff.mp ((same _).trans finish.run)),ready⟩
  | skip move _ ih =>
    obtain ⟨u,w,r⟩ := ih ready same
    exact ⟨u,.skip (step_iff.mp ((same _).trans move.run)) w,r⟩
  | emit move noChange _ ih =>
    cases noChange
    obtain ⟨u,changed,r⟩ := next ready x _
    obtain ⟨v,w,r'⟩ := ih r (fun q => (stable changed q).trans (same q))
    exact ⟨v,.emit (step_iff.mp ((same _).trans move.run)) changed w,r'⟩

theorem ordinary_global {h : Store} {g x v}
    (node : h.node 0 = some g) (linked : h.Linked) (acyclic : h.Acyclic)
    (loop : writable g cursor = true) (test : writable g marker = true)
    (own : g.own (.string x) = some (attributes v)) :
    ∃ ks t, Walk (visit x) h (start 0) ks t ∧ ks.Nodup ∧ x ∈ ks ∧
      ForInGuard.count g x ks = 1 ∧ Marked t := by
  obtain ⟨ks,run,_⟩ := Objects.ForIn.total (i := 0) linked acyclic ⟨g,node⟩
    (Nat.le_refl _)
  obtain ⟨t,live,_⟩ := live_view (Objects.ForIn.sound run) x (h := h)
    ⟨g,node,loop,test⟩ (fun _ => rfl)
  exact ⟨ks,t,live,ambient_marked node own live⟩

end JsProof.Test262.VariableGlobal
