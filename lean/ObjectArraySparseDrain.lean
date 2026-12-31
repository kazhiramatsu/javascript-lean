import ObjectArraySparseIterator

/-! Replay any suffix of a fresh sparse array's default values iterator. Every next result preserves the source and both ancestors. The last advance closes the iterator. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.Indexed.Holes
open Literal (read_data)
open Assign (indexKey)

theorem suffix {n k h} (live : Present h n) (small : n ≤ Arrays.maxLength)
    (remaining : Nat) (eq : n = k + remaining) (p : Layout) :
    ∃ z, Collected (plain p) ⟨h,⟨some 2,.value,k⟩⟩ (List.replicate remaining .undef) z ∧
      Present z.heap n ∧ z.cursor.source = none := by
  have limit : n ≤ ArraySearch.limit := Nat.le_trans small (by decide)
  induction remaining generalizing h k with
  | zero =>
    let w : World Unit := ⟨h,⟨some 2,.value,k⟩⟩
    let last := finish p (stopped w)
    have done := (emitted p (stopped w) .undef true).2
    have len : (plain p).length w 2 = some (n,w) :=
      congrArg (fun x => x.map (fun i => (i,w))) (Literal.length live.obj rfl limit)
    exact ⟨last.2,.stop (j:=last.1) (.exhausted (a:=2) rfl len limit (Nat.le_of_eq eq))
      (read_data (x:=.primitive (.flag true)) (w:=true) (e:=true) (c:=true) done.2.1 rfl),
      preserved live done.2.2.1,rfl⟩
  | succ m ih =>
    let w : World Unit := ⟨h,⟨some 2,.value,k⟩⟩
    let next := emit p (advance w k) .undef false
    have result := (emitted p (advance w k) .undef false).2
    have remain : n = k+1+m := by rw [Nat.add_assoc,Nat.add_comm 1]; exact eq
    have lt : k < n := by rw [remain]; exact Nat.le_add_right _ _
    have keep : Present next.2.heap n := preserved live result.2.2.1
    obtain ⟨z,steps,rest,last⟩ := ih keep remain
    have len : (plain p).length w 2 = some (n,w) :=
      congrArg (fun x => x.map (fun i => (i,w))) (Literal.length live.obj rfl limit)
    have readValue : (plain p).element (advance w k) 2 k = some (.undef,advance w k) :=
      congrArg (fun t => t.map (fun v => (v,advance w k))) (hole live (Nat.lt_of_lt_of_le lt small))
    rw [List.replicate_succ]
    exact ⟨z,.more (j:=next.1) (t:=next.2)
      (.emit (a:=2) rfl len limit lt (.value readValue))
      (read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl)
      (read_data (w:=true) (e:=true) (c:=true) result.2.1 rfl) steps,rest,last⟩

def Drains (n : Nat) :=
  Arrays.Constructs (some 1) [number n] (some (source n)) ∧
  ∃ z, Collected (plain ⟨0,1⟩) (start (initial n) 2 .value) (List.replicate n .undef) z ∧
    Present z.heap n ∧ z.cursor.source = none

theorem drains {n} (small : n ≤ Arrays.maxLength) : Drains n :=
  ⟨(constructed small).1,suffix (constructed small).2 small n (Nat.zero_add _).symm _⟩

end JsProof.Objects.Iteration.Indexed.Holes
