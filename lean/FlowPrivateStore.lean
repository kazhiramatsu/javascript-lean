import FlowPrivateFields
import Test262ClassPrivate

/-! Projection of the Test262 class store onto the general evaluator.
The profile has only primitive field values. Public nodes and all
installed private elements, including the order of shadowing, agree.
Lexical cells and executable code are related at invocation time. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Brand.Profile
open Test262
open Values (Datum)
open Objects (Object)

def address (a : Classes.Address) : Address := ⟨a.receiver,a.owner,a.label⟩

def slot : Classes.Slot → Slot
  | .field v => .field (.primitive v)
  | .method i => .method i
  | .getter i => .accessor (some i) none
  | .setter i => .accessor none (some i)
  | .accessor i j => .accessor (some i) (some j)

def entry (e : Classes.Address × Classes.Slot) := (address e.1,slot e.2)

structure Related (s : World) (h : Classes.Store) : Prop where
  objects : s.heap.nodes = h.nodes
  slots : s.heap.extra.privateSlots = h.extra.slots.map entry

def embed (h : Classes.Store) : World :=
  {heap := {nodes := h.nodes,extra := {privateSlots := h.extra.slots.map entry}}}

theorem embedded (h : Classes.Store) : Related (embed h) h := ⟨rfl,rfl⟩

variable {s t : World} {h : Classes.Store} {a b : Classes.Address} {v : Classes.Slot}
  {o : Object} {sys : Machine}

theorem address_injective (eq : address a = address b) : a = b := by
  cases a
  cases b
  cases eq
  rfl

theorem lookup_map (a : Classes.Address) (xs : List (Classes.Address × Classes.Slot)) :
    lookup (address a) (xs.map entry) = (Classes.lookup a xs).map slot := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b,w⟩ := p
    by_cases eq : a = b
    · cases eq
      simp only [List.map,entry,lookup,Classes.lookup,ite_true,Option.map]
    · have ne : address a ≠ address b := fun h => eq (address_injective h)
      simp only [List.map,entry,lookup,Classes.lookup,ite_eq_right eq,ite_eq_right ne,ih]

theorem Related.live (same : Related s h) {i : Nat} (node : h.node i = some o) :
    s.heap.node i = some o := by
  rw [Objects.Heap.node,same.objects]
  exact node

theorem Related.find (same : Related s h) (a : Classes.Address) :
    Brand.find s.heap (address a) = (Classes.findSlot h a).map slot := by
  rw [Brand.find,same.slots]
  exact lookup_map a _

theorem Related.put (same : Related s h) (a : Classes.Address) (v : Classes.Slot) :
    Related {s with heap := Brand.put s.heap (address a) (slot v)} (Classes.putSlot h a v) := by
  refine ⟨same.objects,?_⟩
  change (address a,slot v) :: s.heap.extra.privateSlots =
    entry (a,v) :: h.extra.slots.map entry
  rw [same.slots]
  rfl

def reply {α β : Type} (f : α → β) : Objects.Completion α → Exit β
  | .normal x => .ok (f x)
  | .throwValue v => .error (.throwValue v)
  | .typeError => .error .typeError

def Agrees {α β : Type} (sys : Machine) (s : World) (code : Action β) (f : α → β)
    (out : Objects.Outcome Classes.Memory α) : Prop :=
  ∃ t, Runs sys code s (reply f out.1) t ∧ Related t out.2

theorem Agrees.exact {α β : Type} {code : Action β} {f : α → β}
    {out : Objects.Outcome Classes.Memory α} {r : Exit β}
    (same : Agrees sys s code f out) (done : Runs sys code s r t) :
    r = reply f out.1 ∧ Related t out.2 := by
  obtain ⟨_,ran,post⟩ := same
  obtain ⟨rfl,rfl⟩ := done.deterministic ran
  exact ⟨rfl,post⟩

theorem install (same : Related s h) (live : h.node a.receiver = some o)
    (v : Classes.Slot) :
    Agrees sys s (Brand.install (address a) (slot v)) id (Classes.install h a v) := by
  have link := same.find a
  have valid : s.heap.node (address a).receiver = some o := same.live live
  rw [Classes.install]
  cases seen : Classes.findSlot h a with
  | none =>
    rw [seen] at link
    exact ⟨_,(insert_iff valid link).mpr ⟨rfl,rfl⟩,same.put a v⟩
  | some prev =>
    rw [seen] at link
    exact ⟨_,(duplicate_iff (old := slot prev) valid link).mpr ⟨rfl,rfl⟩,same⟩

end JsProof.Flow.Brand.Profile
