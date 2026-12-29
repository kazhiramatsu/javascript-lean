import Test262DescriptorBagInstall

/-! An empty constructor allocates its normal prototype before the
writable prototype slot is replaced. The new receiver uses the value
read back from the constructor. Hidden function metadata and the
original prototype's constructor backlink are unobservable here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorBag
open Objects

def link (p : ObjectId) := Descriptor.data (.object p) true false false

def make (h : Store) : ObjectId × Store :=
  let (p,t) := h.allocate plain
  t.allocate (callable.put (key "prototype") (link p))

def replaced (h : Store) (p : ObjectId) :=
  let before := callable.put (key "prototype") (link h.nodes.length)
  (make h).2.setNode (make h).1 (before.put (key "prototype") (link p))

def child (h : Store) (p : ObjectId) :=
  (replaced h p).allocate {prototype := some p}

theorem replacement (h : Store) (p : ObjectId) :
    let (j,t) := make h
    let u := replaced h p
    Set invoke t j (key "prototype") (.object p) (.object j) 1 (.normal true,u) ∧
    Get invoke u j (key "prototype") (.object j) 1 (.normal (.object p),u) := by
  let before := callable.put (key "prototype") (link h.nodes.length)
  have hit : (make h).2.node (make h).1 = some before :=
    Heap.node_allocate (h.allocate plain).2 before
  have found : before.own (key "prototype") = some (link h.nodes.length) := Object.own_put ..
  exact ⟨⟨_,.own hit found,.data (.replace hit found)⟩,
    ⟨_,.own (Heap.node_setNode hit _) (Object.own_put ..),.data⟩⟩

theorem child_fresh (h : Store) (p : ObjectId) :
    (replaced h p).node (child h p).1 = none ∧
    (child h p).2.node (child h p).1 = some {prototype := some p} :=
  ⟨Heap.allocate_fresh (replaced h p) {prototype := some p},Heap.node_allocate ..⟩

-- No inherited descriptor can contribute a key to the fresh child's
-- own-key snapshot, irrespective of its enumerability or callback.
theorem inherited_skipped (h : Store) (p : ObjectId) (fuel : Nat) :
    let (j,t) := child h p
    Properties.DefinesMany hooks t fuel target j (.normal (.object target),t) :=
  .ready (child_fresh h p).2 .nil .finish

def prepareSource (h : Store) (i : ObjectId) : Option (List Item) →
    Option (ObjectId × Store)
  | none => some (i,h)
  | some items => do
    let (j,t) := child h i
    return (j,← setup j t items)

inductive Source (h : Store) (i : ObjectId) : Option (List Item) →
    ObjectId × Store → Prop where
  | direct : Source h i none (i,h)
  | derived : Installed (child h i).1 (child h i).2 items t →
      Source h i (some items) ((child h i).1,t)

theorem source_iff {h i extension s} :
    prepareSource h i extension = some s ↔ Source h i extension s := by
  constructor
  · intro ok
    cases extension with
    | none => cases ok; exact .direct
    | some items =>
      rw [prepareSource] at ok
      obtain ⟨_,ran,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .derived (setup_iff.mp ran)
  · intro ok
    cases ok with
    | direct => rfl
    | derived installed =>
      rw [prepareSource]
      exact Assign.bind_some_iff.mpr ⟨_,setup_iff.mpr installed,rfl⟩

end JsProof.Test262.DescriptorBag
