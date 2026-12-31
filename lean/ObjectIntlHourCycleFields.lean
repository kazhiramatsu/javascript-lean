import ObjectIntlHourCycleResolve
import ObjectIntlResolved

/-!
Create the locale, hourCycle and hour12 data properties in one
fresh record. Omission of a cycle in the selected pattern omits
both fields, including inherited lookup on a clean Object.prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.HourCycle
open Values (Text)
open Options (ascii field)

open Options.Record (ordinary string)
open ArrayCallback (boolean)
open ResultField (Visible)

def fields (tag : Text) (hc : Option Code) :=
  let o := ordinary.put (field "locale") (.fresh (string tag))
  match hc with
  | none => o
  | some x =>
    (o.put (field "hourCycle") (.fresh (string x.id))).put
      (field "hour12") (.fresh (boolean x.short))

def clock (x : Code) := string x.id
def twelve (x : Code) := boolean x.short

theorem descriptors (tag : Text) (hc : Option Code) :
    (fields tag hc).prototype = some 0 ∧
    (fields tag hc).own (field "locale") = some (.fresh (string tag)) ∧
    (fields tag hc).own (field "hourCycle") = (hc.map clock).map Descriptor.fresh ∧
    (fields tag hc).own (field "hour12") = (hc.map twelve).map Descriptor.fresh := by
  cases hc <;> exact ⟨rfl,rfl,rfl,rfl⟩

structure Seen {S : Type} (tag : Text) (hc : Option Code) (h : Heap S) (i : ObjectId) : Prop where
  built : h.node i = some (fields tag hc)
  language : Visible h i "locale" (some (string tag))
  cycle : Visible h i "hourCycle" (hc.map clock)
  short : Visible h i "hour12" (hc.map twelve)
  missing : hc = none → Visible h i "hour" none

theorem seen {S : Type} (tag hc) {h : Heap S} (parent : h.node 0 = some {}) :
    let t := h.allocate (fields tag hc)
    h.node h.nodes.length = none ∧ Seen tag hc t.2 h.nodes.length := by
  have hit := Heap.node_allocate h (fields tag hc)
  obtain ⟨p,a,b,c⟩ := descriptors tag hc
  refine ⟨Heap.allocate_fresh h (fields tag hc),hit,?_,?_,?_,?_⟩
  · exact ResultField.visible hit p a (Heap.allocate_preserves parent _) rfl rfl
  · exact ResultField.visible hit p b (Heap.allocate_preserves parent _) rfl rfl
  · exact ResultField.visible hit p c (Heap.allocate_preserves parent _) rfl rfl
  · intro eq
    subst hc
    exact ResultField.visible hit p rfl (Heap.allocate_preserves parent _) rfl rfl

end JsProof.Objects.Intl.HourCycle
