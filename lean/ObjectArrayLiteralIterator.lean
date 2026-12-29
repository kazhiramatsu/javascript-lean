import ObjectIteratorIndexedDrain
import ObjectArrayJoinDense

/-!
The default values iterator over a fresh array with dense own data.
Every emitted result has observable value and done fields. Its allocation
preserves the source. The theorem is independent of element values, object
ids, heap state, array length and iterator layout. Passive reads admit the
same observation in the 2025 and 2026 cursor models.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Indexed.Literal
open ArrayJoin (item)
open Assign (indexKey lengthKey)
variable {S : Type} {h : Heap S} {a n k : Nat} {o : Object} {key : Key}
  {x : Value} {w e c : Bool} {xs : List Value}

theorem read_data (node : h.node a = some o) (field : o.own key = some (.data x w e c)) :
    read h a key = some x := by
  have path : Search h a key 1 (some ⟨a,.data x w e c⟩) := .own node field
  have room : 1 ≤ h.nodes.length := Nat.le_trans (Nat.succ_pos _) (Heap.node_lt node)
  rw [read,(path.mono room).run];rfl

theorem length (node : h.node a = some o) (field : o.own lengthKey = some (Arrays.lengthDesc n true))
    (small : n ≤ ArraySearch.limit) : size h a = some n := by
  rw [size,read_data node field]
  change some (ArraySearch.toLength (ArraySearch.truncate (.ofNat n))) = _
  rw [ArraySearch.length_nat small]

theorem suffix (p : Layout) (node : h.node a = some o)
    (field : o.own lengthKey = some (Arrays.lengthDesc n true))
    (small : n ≤ ArraySearch.limit) (left : n = k+xs.length)
    (slots : ∀ i v, item xs i = some v → o.own (indexKey (k+i)) = some (.fresh v)) :
    ∃ z, Collected (plain p) ⟨h,⟨some a,.value,k⟩⟩ xs z ∧
      z.heap.node a = some o ∧ z.cursor.source = none := by
  induction xs generalizing h k with
  | nil =>
    let w : World S := ⟨h,⟨some a,.value,k⟩⟩
    let last := finish p (stopped w)
    have done := (emitted p (stopped w) .undef true).2
    have len : (plain p).length w a = some (n,w) :=
      congrArg (fun x => x.map (fun i => (i,w))) (length node field small)
    exact ⟨last.2,.stop (j:=last.1) (.exhausted (a:=a) rfl len small (Nat.le_of_eq left))
      (read_data (x:=.primitive (.flag true)) (w:=true) (e:=true) (c:=true) done.2.1 rfl),
      done.2.2.1 a _ node,rfl⟩
  | cons x xs ih =>
    let w : World S := ⟨h,⟨some a,.value,k⟩⟩
    let next := emit p (advance w k) x false
    have result := (emitted p (advance w k) x false).2
    have keep : next.2.heap.node a = some o := result.2.2.1 a _ node
    have remain : n = k+1+xs.length := by
      rw [Nat.add_assoc,Nat.add_comm 1];exact left
    have rest : ∀ i v, item xs i = some v → o.own (indexKey (k+1+i)) = some (.fresh v) := by
      intro i v hit
      rw [Nat.add_assoc,Nat.add_comm 1];exact slots (i+1) v hit
    obtain ⟨z,tech,life,end_⟩ := ih keep remain rest
    have len : (plain p).length w a = some (n,w) :=
      congrArg (fun x => x.map (fun j => (j,w))) (length node field small)
    have readValue : (plain p).element (advance w k) a k = some (x,advance w k) :=
      congrArg (fun t => t.map (fun v => (v,advance w k))) (read_data node (slots 0 x rfl))
    have live : k < n := by rw [remain];exact Nat.le_add_right _ _
    exact ⟨z,.more (j:=next.1) (t:=next.2)
      (.emit (a:=a) rfl len small live (.value readValue))
      (read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl)
      (read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl) tech,life,end_⟩

theorem dense (p : Layout) (node : h.node a = some (ArrayJoin.Dense.array id xs))
    (small : xs.length ≤ Arrays.maxLength) :
    ∃ z, Collected (plain p) (start h a .value) xs z ∧
      z.heap.node a = some (ArrayJoin.Dense.array id xs) ∧ z.cursor.source = none := by
  refine suffix p node (n:=xs.length) rfl (Nat.le_trans small (by decide))
    (Nat.zero_add _).symm ?_
  intro i v hit
  rw [Nat.zero_add]
  exact ArrayJoin.Dense.property id small hit
end JsProof.Objects.Iteration.Indexed.Literal
