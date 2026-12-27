import Test262ArgumentDefaultsInit

/-!
Bridge projected default reads to ordinary ECMAScript [[Get]].
A missing actual visits the empty numeric region of Object.prototype.
Explicit undefined remains an own data slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentDefaults
open Values Objects

open ArgumentScripts (calleeKey own_other withMethods)
open DescriptorScripts (root)

theorem allowed {p : Prop} [Decidable p] {u : Unit} (ok : guard p = some u) : p := by
  by_cases good : p
  · exact good
  · simp only [guard,good] at ok
    cases ok

theorem Entered.actuals {p m} (entry : Entered p m) :
    p.values.length ≤ Arrays.maxLength ∧ m.id = 1 ∧ m.heap.node root = some {} ∧
    m.heap.node m.id = some (withMethods true (Arguments.visible root p.values) 2 3) := by
  obtain ⟨_,i,h,made,rfl⟩ := entry
  rw [DescriptorScripts.actuals] at made
  obtain ⟨u,small,made⟩ := Defaults.splitBind made
  cases made
  refine ⟨allowed small,rfl,?_,?_⟩
  · unfold Program.setup Heap.node
    rw [ArgumentScripts.setup_nodes]
    rfl
  · unfold Program.setup Heap.node
    rw [ArgumentScripts.setup_nodes]
    rfl

theorem index_fresh : ∀ i : Nat, i < 8 → Assign.indexKey i ≠ calleeKey
  | 0,_ => by decide
  | 1,_ => by decide
  | 2,_ => by decide
  | 3,_ => by decide
  | 4,_ => by decide
  | 5,_ => by decide
  | 6,_ => by decide
  | 7,_ => by decide
  | j+8,h => False.elim ((Nat.not_le_of_gt h) (Nat.le_add_left 8 j))

theorem Entered.initial_index {p m} (entry : Entered p m) (i : Nat) (small : i < 8) :
    ∃ o, m.heap.node m.id = some o ∧ o.prototype = some root ∧
      o.own (Assign.indexKey i) = (Arguments.atIndex p.values i).map Descriptor.fresh := by
  obtain ⟨bound,_,_,node⟩ := entry.actuals
  refine ⟨_,node,rfl,?_⟩
  rw [own_other (index_fresh i small) (by intro hit; cases hit)]
  exact Arguments.initial_index _ _ _ bound (Nat.lt_trans small (by decide))

theorem Entered.initial_length {p m} (entry : Entered p m) :
    ∃ o, m.heap.node m.id = some o ∧
      o.own Assign.lengthKey = some (Arguments.size p.values.length) := by
  obtain ⟨_,_,_,node⟩ := entry.actuals
  refine ⟨_,node,?_⟩
  rw [own_other (by decide) (by intro hit; cases hit)]
  exact Arguments.initial_length _ _

def KeyRef.key : KeyRef → Key
  | .index i => Assign.indexKey i
  | .size => Assign.lengthKey

def KeyRef.admissible : KeyRef → Prop
  | .index i => i < 8
  | .size => True

theorem Entered.get {p m} (entry : Entered p m) (k : KeyRef) (ok : k.admissible)
    (call : Calls DescriptorScripts.State) :
    Get call m.heap m.id k.key (.object m.id) 2 (.normal (k.read p.values),m.heap) := by
  cases k with
  | size =>
    obtain ⟨_,node,own⟩ := entry.initial_length
    exact ⟨_,.own node own,.data⟩
  | index i =>
    obtain ⟨_,node,proto,own⟩ := entry.initial_index i ok
    rw [KeyRef.read,KeyRef.key]
    cases found : Arguments.atIndex p.values i with
    | some v =>
      rw [found] at own
      exact ⟨_,.own node own,.data⟩
    | none =>
      rw [found] at own
      exact ⟨none,.parent node own proto (.missing entry.actuals.2.2.1 rfl rfl),.absent⟩
end JsProof.Test262.ArgumentDefaults
