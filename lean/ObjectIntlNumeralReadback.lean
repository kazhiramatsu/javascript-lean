import ObjectIntlNumeralScope
import ObjectIntlResolved

/-!
Projection of resolvedOptions to two fresh own data properties.
Use a fresh ordinary object for each readback. No claims are made
about the values of unobserved service-specific properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Numeral
open Values (Text)
open Options (field)
open Options.Record (result string localeKey)

def surface (r : ResultSlots) := result r.locale [("numberingSystem",r.system)]
abbrev Memory := Heap Unit

structure Readback (h : Memory) (r : ResultSlots) : Prop where
  fresh : h.node h.nodes.length = none
  locale : ∀ call, Get call (h.allocate (surface r)).2 h.nodes.length
    localeKey (.object h.nodes.length) 1 (.normal (string r.locale),(h.allocate (surface r)).2)
  system : ∀ call, Get call (h.allocate (surface r)).2 h.nodes.length
    (field "numberingSystem") (.object h.nodes.length) 1
    (.normal (string r.system),(h.allocate (surface r)).2)

theorem readback (h : Memory) (r : ResultSlots) : Readback h r := by
  have hit := Heap.node_allocate h (surface r)
  refine ⟨Heap.allocate_fresh h (surface r),?_,?_⟩
  · intro call
    exact ⟨_,.own hit (show (surface r).own localeKey = some (.fresh (string r.locale)) from rfl),.data⟩
  · intro call
    exact ⟨_,.own hit (show (surface r).own (field "numberingSystem") =
      some (.fresh (string r.system)) from rfl),.data⟩

end JsProof.Objects.Intl.Numeral
