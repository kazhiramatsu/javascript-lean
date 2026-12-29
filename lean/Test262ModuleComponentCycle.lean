import Test262ModuleComponentWait

/-!
A two-node DFS component reached after a previously completed setup.
The descendant sees an ancestor on the active stack before its async
order is set. It executes synchronously, remains on the stack, and is
popped when its ancestor suspends. Neither index nor order is pinned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleComponent

structure Frame where
  name : String
  index : Nat
  ancestor : Nat
  order : Option Nat
  deriving Repr, DecidableEq

def Frame.lower (f required : Frame) :=
  {f with ancestor := min f.ancestor required.ancestor}

def Frame.finish (f root : Frame) : ModuleSync.Phase :=
  if f.order.isSome then .asynchronous else .evaluated root.order.isNone

structure Closed where
  cycle : Cycle
  root : ModuleSync.Phase
  member : ModuleSync.Phase
  deriving Repr

def pop (root member : Frame) : Option Closed := do
  guard (root.index == root.ancestor && member.ancestor < member.index)
  return ⟨⟨root.name,member.name⟩,root.finish root,member.finish root⟩

def visit (first second : String) (index order : Nat) : Option Closed :=
  let root : Frame := ⟨first,index,index,none⟩
  let child : Frame := ⟨second,index+1,index+1,none⟩
  -- The active back edge adds no pending dependency.
  let member := child.lower root
  if root.order.isNone && member.ancestor != member.index then
    pop {(root.lower member) with order := some order} member
  else none

theorem popped (first second : String) (index order : Nat) :
    visit first second index order =
      some ⟨⟨first,second⟩,.asynchronous,.evaluated false⟩ := by
  have lo := Nat.le_succ index
  have diff : (index != index+1) = true := by
    change (!decide (index = index+1)) = true
    rw [decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_self _))]
    rfl
  have same : (index == index) = true := decide_eq_true rfl
  simp only [visit,Frame.lower,Nat.min_eq_right lo,Nat.min_self,diff]
  change pop ⟨first,index,index,some order⟩ ⟨second,index+1,index,none⟩ = _
  unfold pop
  rw [same]
  simp only [decide_eq_true (Nat.lt_succ_self index)]
  rfl

def explore (p : Program) (index order : Nat) :=
  if p.starter.code.dep = p.member.name ∧ p.member.code.dep = p.starter.name ∧
      p.member.name ≠ p.starter.name then
    visit p.starter.name p.member.name index order
  else none

theorem cycle_of_graph {p : Program} (ok : p.shape) (index order : Nat) :
    explore p index order = some ⟨p.cycle,.asynchronous,.evaluated false⟩ := by
  unfold explore
  rw [ite_eq_left (backEdge ok)]
  exact popped _ _ _ _

theorem not_early (c : Cycle) :
    ModuleFrontier.Gathers ⟨db,c.phase false⟩ [] [c.member] [c.member] ∧
    ¬ ModuleSync.Checks ⟨db,c.phase false⟩ [] [c.member] true := by
  have pending : ModuleSync.inspect ⟨db,c.phase false⟩ [] c.member = some .block := by
    unfold ModuleSync.inspect
    simp only [(member_pending c).1]
    rfl
  have gathered : ModuleFrontier.Gathers ⟨db,c.phase false⟩ [] [c.member] [c.member] :=
    .retain pending .done
  exact ⟨gathered,fun ok => by cases gathered.empty_iff.mpr ok⟩

end JsProof.Test262.ModuleComponent
