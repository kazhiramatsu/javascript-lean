import ObjectArrayConcat
import ObjectArraySearchGap

/-!
ECMA-262 (2025) §23.1.3.2. A spread segment can reserve any number
of holes without changing the allocated array. Ordinary HasProperty
must check every prototype, including inherited non-enumerable keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayConcat.Sparse
open Values

open ArrayCallback.Gap (Span clear)
open ArraySearch.Gap (Plain)
variable {S : Type}

def span (n : Nat) : Span := ⟨0,n,n,false⟩

def free (h : Heap S) (id n : Nat) :=
  decide (n ≤ Arrays.maxLength) && clear (span n) h id h.nodes.length

variable {ops : Ops S} {h t z : Heap S} {i src id target n off : Nat}

theorem limit (empty : free h src n = true) : n ≤ ArraySearch.limit :=
  Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp empty).1)
    (by decide : Arrays.maxLength ≤ ArraySearch.limit)

theorem missing (empty : free h src n = true) (lt : i < n) :
    Search h src (Assign.indexKey i) h.nodes.length none := by
  obtain ⟨bound,clearRange⟩ := Bool.and_eq_true_iff.mp empty
  apply ArrayCallback.Gap.missing clearRange
  rw [Span.outside,Arrays.indexKey_parses (Nat.lt_of_lt_of_le lt (of_decide_eq_true bound))]
  dsimp only
  intro yes
  rcases of_decide_eq_true yes with late|early|after
  · exact Nat.not_le_of_lt lt late
  · exact Nat.not_lt_zero i early
  · exact Nat.not_le_of_lt lt after

theorem undefined (calls : Calls S) (empty : free h src n = true) (lt : i < n) :
    Get calls h src (Assign.indexKey i) (.object src) h.nodes.length (.normal .undef,h) :=
  ⟨none,missing empty lt,.absent⟩

theorem probe (plain : Plain ops.range.edit.base)
    (empty : free h src n = true) (lt : i < n) :
    ArrayEdit.probe ops.range.edit h src i = some (.normal none,h) := by
  obtain ⟨calls,box,convert,ordinary⟩ := plain
  rw [ArrayEdit.probe,ordinary]
  apply ArraySearch.missing (by intro bad;cases bad)
  change (search h src _ h.nodes.length).map _ = _
  rw [(missing empty lt).run]
  rfl

theorem copies (plain : Plain ops.range.edit.base) (empty : free h src n = true)
    (xs : List Nat) (bound : ∀ j ∈ xs, j < n) :
    ArrayRange.Steps ops.range h
      (xs.map fun k => .edit (.copy src target k (off+k))) (.normal (),h) := by
  induction xs with
  | nil => exact .done
  | cons i xs ih =>
    exact .more (copy_hole (ops:=ops) (target:=target) (n:=off)
      (probe plain empty (bound i (.head xs)))) (ih fun j mem => bound j (.tail _ mem))

theorem loop_bound (k : Nat) (xs : List Nat) (le : k ≤ n)
    (below : ∀ j ∈ xs, j < n) : ∀ j ∈ List.range.loop k xs, j < n := by
  induction k generalizing xs with
  | zero => exact below
  | succ k ih =>
    apply ih (k::xs) (Nat.le_of_succ_le le)
    intro j member
    cases member with
    | head => exact le
    | tail _ mem => exact below j mem

theorem reserved (plain : Plain ops.range.edit.base) (empty : free h src n = true) :
    ArrayRange.Steps ops.range h ((Chunk.spread src n).jobs target off) (.normal (),h) :=
  copies plain empty (List.range n) (loop_bound n [] (Nat.le_refl n) (by intro j jn; cases jn))

theorem spread (plain : Plain ops.range.edit.base)
    (start : beginCall ops h (.object id) = some (.normal (id,target),t))
    (first : segment ops t (.object id) = some (.normal (.spread id 0),t))
    (second : segment ops t (.object src) = some (.normal (.spread src n),t))
    (empty : free t src n = true)
    (finished : finish ops target t n = some (.normal (.object target),z)) :
    Executes ops h (.object id) [.object src] (.normal (.object target),z) n := by
  have receiver : select ops t 0 (.object id) = some (.normal (.spread id 0),t) := by
    rw [select,first];rfl
  have arg : select ops t 0 (.object src) = some (.normal (.spread src n),t) := by
    rw [select,second]
    exact ite_eq_left (show 0+n ≤ ArraySearch.limit by rw [Nat.zero_add];exact limit empty)
  refine .run start (.more receiver .done (.more arg (reserved plain empty) ?_))
  change Visits ops target t (0+n) [] _ _
  rw [Nat.zero_add]
  exact .done finished

end JsProof.Objects.ArrayConcat.Sparse
