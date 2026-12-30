import ObjectIntlOptionsProjectedSelection
import ObjectIntlLanguageEntry

/-!
The initialized receiver owns one projected field. A successful call
uses that receiver's internal slot, then allocates a new ordinary result
and exposes the field only if the style or notation allows it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionsProjected
open Values (Text)
open Options (Decision)
open Options.Choice (Input textValue Store)
open ResultField (Visible slot)
abbrev Cache := ObjectId → Field → Option (Option Value)

def value (s : Site) (t : Text) := if enabled s then some (textValue t) else none

def remember (previous : Cache) (i : ObjectId) (k : Field) (v : Option Value) : Cache :=
  fun j key => if i = j ∧ key = k then some v else previous j key

def resolve (brands : Slots) (cache : Cache) (k : Field) (self : Value)
    (h : Store) : Option (Outcome Unit ObjectId) :=
  enter brands Service.number.name self [] h fun i _ t => do
    let v ← cache i k
    let (j,u) := t.allocate (slot k.key v)
    return (.normal j,u)

def Returns (k : Field) (v : Option Value) :=
  ∀ (h : Store) (i : ObjectId) (brands : Slots) (old : Cache), h.node 0 = some {} →
    let tagged := register brands i .number
    let cache := remember old i k v
    let (j,u) := h.allocate (slot k.key v)
    initialized tagged Service.number.name (.object i) = true ∧ cache i k = some v ∧
    resolve tagged cache k (.object i) h = some (.normal j,u) ∧
    h.node j = none ∧ u.node j = some (slot k.key v) ∧
    (slot k.key v).own (Options.field k.key) = v.map Descriptor.fresh ∧ Visible u j k.key v

theorem returns (k v) : Returns k v := by
  intro h i brands old parent
  have recorded : remember old i k v i k = some v := by
    rw [remember,ite_eq_left (And.intro rfl rfl)]
  have entry := initialized_here brands i .number
  refine ⟨entry,recorded,?_,(ResultField.fresh k.key v).allocated h parent⟩
  unfold resolve
  rw [accepts (show register brands i .number i Service.number.name = true from entry),recorded]
  rfl

def RangeFailure := ∀ (h : Store) (proto : ObjectId),
  let (c,t) := LocaleEntry.range proto h
  c = .throwValue (.object h.nodes.length) ∧ h.node h.nodes.length = none ∧
  t.node h.nodes.length = some {prototype:=some proto}

theorem failure : RangeFailure :=
  fun h proto => ⟨rfl,Heap.allocate_fresh h {prototype:=some proto},Heap.node_allocate _ _⟩

structure Evaluated (s : Site) (x : Input) (d : Decision) : Prop where
  read : Selected s x d
  condition : exposed s x = enabled s
  success : ∀ t, d = .accepted t → Returns s.field (value s t)
  abrupt : d = .rangeError → schedule s.field d = s.field.through ∧ RangeFailure

theorem evaluated {s x} (source : closed s x = true) (good : usable x = true) :
    Evaluated s x (decision s.field x) :=
  ⟨selected source good,exposure s x,fun _ _ => returns _ _,fun error => by rw [error];exact ⟨rfl,failure⟩⟩

end JsProof.Objects.Intl.OptionsProjected
