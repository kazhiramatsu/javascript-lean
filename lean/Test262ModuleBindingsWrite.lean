import Test262ModuleBindingsArrays

/-!
A definition's site is the identity of its extensible function
object. In the single-write projection, a previously absent key becomes
a fresh data property. The proof applies to any ordinary prototype chain
with no matching descriptor, and specializes to the projected heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleBindings
open Values

open ModuleLive Objects

def fieldKey (name : String) := Key.string ((bytes name).map Char.toNat)

-- Project a fresh function object and its prototypes to one fresh
-- data key. Intrinsic function properties, inherited accessors and
-- the original prototype's own names are excluded by Read.function.
def made (key : Key) (v : Datum) : Object :=
  ({} : Object).put key (.fresh (.primitive v))

theorem field_creation {S : Type} (calls : Calls S) {h : Heap S} {i k o fuel}
    (node : h.node i = some o) (ext : o.extensible = true)
    (own : o.own k = none) (absent : Search h i k fuel none) (v : Datum) :
    Objects.Set calls h i k (.primitive v) (.object i) fuel
      (.normal true,h.setNode i (o.put k (.fresh (.primitive v)))) :=
  ⟨none,absent,.absent (.create node own ext)⟩

theorem created {S : Type} (calls : Calls S) (h : Heap S) (k v) :
    let item := h.allocate {}
    Objects.Set calls item.2 item.1 k (.primitive v) (.object item.1) 1
      (.normal true,item.2.setNode item.1 (made k v)) :=
  field_creation calls (h.node_allocate {}) rfl rfl (.missing (h.node_allocate {}) rfl rfl) v

theorem installed (k v) : (made k v).own k = some (.fresh (.primitive v)) :=
  Object.own_put _ _ _

def attach (s : World) (k : Location) (name : String) (v : Datum) : Option World := do
  let .value (.callable site _ _) ← ModuleLive.get s.env k | none
  guard (decide (site = k))
  guard s.properties.isEmpty
  let events := Event.write k name v :: s.events
  return {s with properties := [(k,name,v)], events}

theorem attached {s k name v t} (ok : attach s k name v = some t) :
    (∃ display kind, ModuleLive.get s.env k = some (.value (.callable k display kind))) ∧
    s.properties = [] ∧ t.properties = [(k,name,v)] ∧ t.env = s.env := by
  unfold attach at ok
  obtain ⟨x,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases x with
  | raised => cases ok
  | value item =>
    cases item <;> try cases ok
    obtain ⟨_,eq,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,empty,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    cases of_decide_eq_true (ModuleTree.allowed eq)
    exact ⟨⟨_,_,got⟩,List.isEmpty_iff.mp (ModuleTree.allowed empty),rfl,rfl⟩

end JsProof.Test262.ModuleBindings
