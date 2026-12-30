import ObjectIntlDateStyleColumn
import ObjectIntlResultField
import ObjectIntlLanguageEntry
import ObjectReflectOrdinary

/-!
For arbitrary preceding heap and unrelated slots, a registered DateTimeFormat receiver resolves its projected property in a fresh ordinary object. The descriptor lookup either yields undefined or allocates a second object whose own value can be read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open Options (field)
open ResultField (Visible slot)
abbrev Store := Heap Unit
abbrev Cache := ObjectId → Field → Option (Option Value)

def remember (old : Cache) (i : ObjectId) (k : Field) (v : Option Value) : Cache :=
  fun j key => if i = j ∧ key = k then some v else old j key
def resolve (brands : Slots) (cache : Cache) (k : Field) (self : Value) (h : Store) :=
  enter brands Service.dateTime.name self [] h fun i _ t => do
    let v ← cache i k
    let (j,u) := t.allocate (slot k.key v)
    return (.normal j,u)

def describe (v : Value) := Reflection.Trap.descriptor 0 (.full (.fresh v))
def DescriptorRead (h : Store) (i : ObjectId) (key : Key) (call : Calls Unit) : Option Value → Prop
  | none => Reflection.Performed 0 call h i (.own key) (.normal .undef,h)
  | some v =>
    let (j,t) := h.allocate (describe v)
    Reflection.Performed 0 call h i (.own key) (.normal (.object j),t) ∧
    Get call t j (field "value") (.object j) 1 (.normal v,t)

theorem observed {h : Store} {i o key v}
    (node : h.node i = some o) (own : o.own key = Option.map Descriptor.fresh v)
    (call : Calls Unit) : DescriptorRead h i key call v := by
  cases v with
  | none => exact ⟨_,node,by rw [own];rfl⟩
  | some value =>
    have contents : (describe value).own (field "value") = some (.fresh value) := rfl
    exact ⟨⟨_,node,by rw [own];rfl⟩,
      ⟨_,.own (Heap.node_allocate h _) contents,.data⟩⟩

def Returns (k : Field) (v : Option Value) :=
  ∀ (h : Store) (i : ObjectId) (brands : Slots) (old : Cache), h.node 0 = some {} →
    let tagged := register brands i .dateTime
    let cache := remember old i k v
    let (j,u) := h.allocate (slot k.key v)
    initialized tagged Service.dateTime.name (.object i) = true ∧ cache i k = some v ∧
    resolve tagged cache k (.object i) h = some (.normal j,u) ∧
    h.node j = none ∧ u.node j = some (slot k.key v) ∧ Visible u j k.key v ∧
    ∀ call, DescriptorRead u j (field k.key) call v

theorem returns (k v) : Returns k v := by
  intro h i brands old parent
  have seen : remember old i k v i k = some v := by
    rw [remember,ite_eq_left (And.intro rfl rfl)]
  have entry := initialized_here brands i .dateTime
  obtain ⟨fresh,node,own,visible⟩ := (ResultField.fresh k.key v).allocated h parent
  refine ⟨entry,seen,?_,fresh,node,visible,observed node own⟩
  unfold resolve
  rw [accepts (show register brands i .dateTime i Service.dateTime.name = true from entry),seen]
  rfl

end JsProof.Objects.Intl.DateStyle
