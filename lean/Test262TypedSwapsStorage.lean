import ObjectTypedMirror
import Test262TypedColumnSuffix
import Test262TypedIndices

/-! Actual byte readback across a pair of stores. Capacity may exceed the active
view length so a larger alias can observe an untouched suffix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSwaps
open Values Objects
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)

abbrev Row := Nat → Datum
abbrev Named (n : Nat) := ∀ i, i < n → KeyProof i

def set (a : Row) (i : Nat) (x : Datum) (j : Nat) := if j = i then x else a j
def stable (w : Witness) (x : Datum) := lane w.view.element x = some x

structure Cells (w : Witness) (le : Bool) (limit : Nat) (a : Row) (s : History) : Prop where
  valid : ∀ u ∈ s, u.Valid
  stable : ∀ i, i < limit → TypedSwaps.stable w (a i)
  read : ∀ pick, Admits pick s → ∀ i, i < limit →
    (Snapshot.mk w le (replay pick s)).value i = .primitive (a i)

variable {w v : Witness} {le : Bool} {a b : Row} {s t : History} {limit i j : Nat}

theorem Cells.transport (given : Cells w le limit a s) (eq : ∀ j, j < limit → a j = b j) :
    Cells w le limit b s := by
  refine ⟨given.valid,?_,?_⟩
  · intro i hi;rw [← eq i hi];exact given.stable i hi
  · intro pick ok i hi;rw [← eq i hi];exact given.read pick ok i hi

structure Common (w v : Witness) : Prop where
  kind : w.view.element = v.view.element
  offset : w.view.offset = v.view.offset
  block : w.view.buffer = v.view.buffer

theorem Common.reflect (same : Common w v) : Common v w :=
  ⟨same.kind.symm,same.offset.symm,same.block.symm⟩

theorem Cells.alias (given : Cells w le limit a s) (eq : Common w v) :
    Cells v le limit a s := by
  refine ⟨given.valid,?_,?_⟩
  · intro i hi
    unfold TypedSwaps.stable
    rw [← eq.kind]
    exact given.stable i hi
  · intro pick ok i hi
    have seen := given.read pick ok i hi
    unfold Snapshot.value Snapshot.span at seen ⊢
    dsimp only at seen ⊢
    rw [eq.block,eq.offset,eq.kind] at seen
    exact seen

theorem Cells.truncate (given : Cells w le limit a s) (hi : i ≤ limit) :
    Cells w le i a s :=
  ⟨given.valid,fun j hj => given.stable j (Nat.lt_of_lt_of_le hj hi),
    fun pick ok j hj => given.read pick ok j (Nat.lt_of_lt_of_le hj hi)⟩

theorem single_frame {x : Datum} (write : Writes w le i [x] [x] s t) (pick : Encoding)
    (other : j ≠ i) : (Snapshot.mk w le (replay pick t)).value j =
      (Snapshot.mk w le (replay pick s)).value j := by
  rcases Nat.lt_or_gt_of_ne other with left | right
  · have same : (region w le j).read (replay pick t) = (region w le j).read (replay pick s) := by
      apply DataViews.pack_congr
      intro m inside
      apply write.earlier
      apply Nat.lt_of_lt_of_le _ (TypedColumn.monotone_region w le left)
      rw [← successive]
      exact Nat.add_lt_add_left inside _
    change (TypedArrayResize.format w.view.element).decode ((region w le j).read _) =
      (TypedArrayResize.format w.view.element).decode ((region w le j).read _)
    rw [same]
  · exact write.unwritten pick right

theorem Cells.store {x : Datum} (given : Cells w le limit a s)
    (good : TypedSwaps.stable w x) (write : Writes w le i [x] [x] s t) :
    Cells w le limit (set a i x) t := by
  refine ⟨write.valid given.valid,?_,?_⟩
  · intro j hj
    unfold set
    split
    · exact good
    · exact given.stable j hj
  · intro pick ok j hj
    unfold set
    split
    · rename_i eq
      subst j
      exact write.read ok (j:=0) rfl
    · rename_i other
      exact (single_frame write pick other).trans
        (given.read pick (fun _ member => ok _ (write.extends member)) j hj)

theorem Cells.construct (given : Cells w le limit a s) (pair : i < j) (bound : j < limit) :
    ∃ r t, Writes w le i [a j] [a j] s r ∧ Writes w le j [a i] [a i] r t ∧
      Cells w le limit (exchange a i j) t := by
  have lo := given.stable i (Nat.lt_trans pair bound)
  have hi := given.stable j bound
  have top : Normalized w.view.element [a j] [a j] := .cons (TypedColumn.lane_iff.mp hi) .nil
  have bot : Normalized w.view.element [a i] [a i] := .cons (TypedColumn.lane_iff.mp lo) .nil
  obtain ⟨r,one⟩ := top.written (w:=w) le i s
  obtain ⟨t,two⟩ := bot.written (w:=w) le j r
  refine ⟨r,t,one,two,((given.store hi one).store lo two).transport ?_⟩
  intro k _
  by_cases atFirst : k = i
  · subst k
    rw [set,ite_eq_right (Nat.ne_of_lt pair),set,ite_eq_left rfl,exchange,ite_eq_left rfl]
  rw [set,set,ite_eq_right atFirst,exchange,ite_eq_right atFirst]

end JsProof.Test262.TypedSwaps
