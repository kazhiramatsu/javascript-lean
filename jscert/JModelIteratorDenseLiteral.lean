import JModelIteratorDenseWalk
import ObjectArrayLiteralIterator

/-!
Allocation followed by the values iterator emits all the original values in order. The source node survives the traversal and the final done result exhausts the cursor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorDense
open Test262 Objects
open AsyncMachine (Ends relation)
open Iteration.Indexed (World Layout plain Collected collect start)
open Flow.IndexedLoop (take resume expect resume_iff take_iff expect_iff)
open Flow.Linear (Code)
variable {S : Type} {w t : World S} {p : Layout} {xs ys : List Objects.Value} {x : Objects.Value}
variable {h : Heap S} {a : ObjectId} {o : Objects.Object} {proto : Option ObjectId}

theorem slots {i : Nat} (atIndex : ArrayJoin.item xs i = some x) :
    i < xs.length ∧ Arrays.slot (xs.map some) i = some x := by
  induction xs generalizing i with
  | nil => cases atIndex
  | cons v xs ih =>
    cases i with
    | zero => exact ⟨Nat.succ_pos _,atIndex⟩
    | succ i =>
      obtain ⟨small,hit⟩ := ih (i:=i) atIndex
      exact ⟨Nat.succ_lt_succ small,hit⟩

theorem fresh (p : Layout) (literal : Arrays.literal proto (xs.map some) = some o)
    (node : h.node a = some o) :
    ∃ t, Ends (walk p xs) (Iteration.Indexed.start h a .value) () t ∧ t.heap.node a = some o ∧
      t.cursor.source = none := by
  have bounds : xs.length ≤ Arrays.maxLength ∧
      o.own Assign.lengthKey = some (Arrays.lengthDesc xs.length true) := by
    rw [Arrays.literal,List.length_map] at literal
    split at literal
    next small => cases literal; exact ⟨small,rfl⟩
    next => cases literal
  have all : ∀ i v, ArrayJoin.item xs i = some v →
      o.own (Assign.indexKey (0+i)) = some (.fresh v) := by
    intro i v hit
    obtain ⟨small,seen⟩ := slots hit
    rw [Nat.zero_add,Arrays.literal_slot literal i (Nat.lt_of_lt_of_le small bounds.1),seen]
    rfl
  obtain ⟨z,ran,same,done⟩ := Iteration.Indexed.Literal.suffix p node bounds.2
    (Nat.le_trans bounds.1 (by decide)) (Nat.zero_add _).symm all
  exact ⟨z,walk_iff.mpr ran,same,done⟩

theorem exact_values (literal : Arrays.literal proto (xs.map some) = some o)
    (node : h.node a = some o) (ran : Ends (walk p ys) (Iteration.Indexed.start h a .value) () t) :
    ys = xs ∧ t.heap.node a = some o ∧ t.cursor.source = none := by
  obtain ⟨z,all,same,closed⟩ := fresh p literal node
  obtain ⟨rfl,rfl⟩ := (walk_iff.mp ran).unique (walk_iff.mp all)
  exact ⟨rfl,same,closed⟩

theorem executable (literal : Arrays.literal proto (xs.map some) = some o)
    (node : h.node a = some o) :
    collect (plain p) (xs.length+1) (Iteration.Indexed.start h a .value) = some (ys,t) ↔
      Ends (walk p ys) (Iteration.Indexed.start h a .value) () t := by
  refine ⟨fun run => walk_iff.mpr (Iteration.Indexed.collected run).1,?_⟩
  intro ran
  have eq := (exact_values literal node ran).1
  exact (walk_iff.mp ran).run (by rw [eq]; exact Nat.lt_succ_self _)

end JsProof.JSCert.Registered.IteratorDense
