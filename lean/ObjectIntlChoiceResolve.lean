import ObjectIntlChoice

/-!
The initialized record of a selected service carries one observable
option. Copies are made after RequireInternalSlot. Other slots and the
rest of the fresh result are outside this projection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Choice
open Values (Text)

def answer (parent : ObjectId) (k : Target) (t : Text) :=
  ({prototype:=some parent} : Object).put k.property.name (.fresh (textValue t))

abbrev Slots := ObjectId → Target → Option Text
def remember (slots : Slots) (i : ObjectId) (k : Target) (u : Text) : Slots :=
  fun j l => if i = j ∧ k = l then some u else slots j l

def resolve (k : Target) (brands : Intl.Slots) (slots : Slots)
    (parent : ObjectId) (self : Value) (h : Store) : Option (Outcome Unit ObjectId) :=
  enter brands k.owner.name self [] h fun i _ t => do
    let v ← slots i k
    let (j,w) := t.allocate (answer parent k v)
    return (.normal j,w)

structure Resolved (k : Target) (brands : Intl.Slots) (slots : Slots)
    (i parent : ObjectId) (h : Store) (expected : Text) : Prop where
  entry : initialized brands k.owner.name (.object i) = true
  stored : slots i k = some expected
  result : ∃ j t obj, resolve k brands slots parent (.object i) h = some (.normal j,t) ∧
    h.node j = none ∧ t.node j = some obj ∧ obj.prototype = some parent ∧
    obj.own k.property.name = some (.fresh (textValue expected)) ∧
    ∀ call, Get call t j k.property.name (.object j) 1 (.normal (textValue expected),t)

theorem finished (k : Target) (h : Store) (parent i : ObjectId) (expected : Text)
    (brands : Intl.Slots) (slots : Slots)
    (ok : initialized brands k.owner.name (.object i) = true) :
    Resolved k brands (remember slots i k expected) i parent h expected := by
  have recorded : remember slots i k expected i k = some expected := by
    rw [remember,ite_eq_left (And.intro rfl rfl)]
  refine ⟨ok,recorded,h.nodes.length,(h.allocate (answer parent k expected)).2,
    answer parent k expected,?_,Heap.allocate_fresh h (answer parent k expected),Heap.node_allocate h (answer parent k expected),
    rfl,Object.own_put ..,fun call => ?_⟩
  · unfold resolve
    rw [accepts ok]
    simp only [recorded]
    rfl
  · exact ⟨some ⟨h.nodes.length,.fresh (textValue expected)⟩,
      .own (Heap.node_allocate h (answer parent k expected)) (Object.own_put ..),.data⟩

theorem wrongReceiver (k : Target) (h : Store) (parent : ObjectId) (self : Value)
    (brands : Intl.Slots) (slots : Slots) (bad : initialized brands k.owner.name self = false) :
    resolve k brands slots parent self h = some (.typeError,h) :=
  reject bad _ _

end JsProof.Objects.Intl.Options.Choice
