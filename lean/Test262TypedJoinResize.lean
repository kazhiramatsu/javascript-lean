import Test262TypedJoinGrowthMemory

/-!
Generalize the join observation to nonzero bytes. The caller saves the
length of the original view, but each indexed read uses the buffer after
the separator's conversion, including any intervening stores.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinResize
open Objects Values
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot)
open TypedArrays (Witness)
open Resizable (Block)
open TypedJoinDetach (Executed executed)

def cell (a : Snapshot) (i : Nat) : Objects.Value :=
  if i < a.record.length.getD 0 then a.value i else .undef

theorem fetch_cell {a : Snapshot} {i : Nat} (small : i < 10)
    (fn : Calls S) (h : Heap S) (fuel : Nat) :
    TypedArrayIndex.fetch fn a h (Assign.indexKey i) (.object a.record.id) fuel =
      some (.normal (cell a i),h) := by
  have key := TypedSearch.key_proof small
  unfold cell
  split
  next hit =>
    cases measured : a.record.length with
    | none =>
      rw [measured] at hit
      exact False.elim (Nat.not_lt_zero _ hit)
    | some n =>
      rw [measured] at hit
      exact (TypedArrayIndex.present key.canonical (key.valid a.record n measured hit) h fuel).2.2 _ _
  next missing =>
    have d := TypedJoinGrowth.absent (a:=a) small missing
    exact (TypedArrayIndex.missing key.canonical d h fuel).2.2 _ _

def matchesAt (a : Snapshot) : Nat → Column → Bool
  | _,[] => true
  | i,x::xs => decide (cell a i = .primitive x) && matchesAt a (i+1) xs

theorem matches_cell {a : Snapshot} {xs : Column} {start i x}
    (ok : matchesAt a start xs = true) (hit : atIndex xs i = some x) :
    cell a (start+i) = .primitive x := by
  induction xs generalizing start i with
  | nil => cases hit
  | cons y ys ih =>
    rw [matchesAt,Bool.and_eq_true] at ok
    cases i with
    | zero => cases hit; exact of_decide_eq_true ok.1
    | succ i =>
      have step := ih ok.2 hit
      rw [Nat.add_assoc,Nat.add_comm 1] at step
      exact step

theorem indexed {a : Snapshot} {xs : Column} (small : xs.length ≤ 10)
    (ok : matchesAt a 0 xs = true) : TypedRange.Indexed a.record a.little a.bytes xs := by
  intro i x hit S fn h fuel
  have bound := TypedArrayIndex.in_range.mp ⟨_,hit⟩
  have same := matches_cell ok hit
  rw [Nat.zero_add] at same
  exact (fetch_cell (a:=a) (Nat.lt_of_lt_of_le bound small) fn h fuel).trans
    (by rw [same])

def record (n : Nat) : Witness := ⟨1,⟨.uint8,0,0,none⟩,.live n⟩
def snapshot (b : Block) : Snapshot := ⟨record b.size,true,b.data⟩

def check (before after : Block) (xs : Column) (sep out : Text) : Bool :=
  decide ((record before.size).length = some xs.length) && decide (xs.length ≤ 10) &&
    Strings.allowed sep && matchesAt (snapshot after) 0 xs &&
      decide (TypedJoin.fold sep 0 [] xs = some out)

theorem observed {before after xs sep out} (ok : check before after xs sep out = true) :
    Executed (record before.size) (snapshot after) sep out := by
  simp only [check,Bool.and_eq_true_iff] at ok
  obtain ⟨⟨⟨⟨old,small⟩,valid⟩,inputs⟩,output⟩ := ok
  exact executed rfl rfl (of_decide_eq_true old) valid
    (indexed (of_decide_eq_true small) inputs) (of_decide_eq_true output)

theorem only_output {before after sep out} (h : Executed before after sep out)
    {actual t} (run : TypedArrays.Join.Joined (TypedJoinDetach.ops sep after) before
      TypedJoinDetach.initial TypedJoinDetach.source (.normal actual,t)) :
    actual = out ∧ t = TypedJoinDetach.changed := by
  cases h.2.2.2 _ run
  exact ⟨rfl,rfl⟩

theorem excludes {before after sep out} (h : Executed before after sep out) (other : Text)
    (different : out ≠ other) :
    ¬ Executed before after sep other := by
  intro bad
  have eq := h.2.2.2 _ bad.2.2.1
  cases eq
  exact different rfl

end JsProof.Test262.TypedJoinResize
