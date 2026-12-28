import ObjectArrayCallbackGap

/-!
Ordinary indexOf and lastIndexOf inspect HasProperty first. Reuse
the callback absence certificate for the exact search window, including
non-zero fromIndex. Includes has different hole semantics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch.Gap
open Values

open ArrayCallback.Gap (Span clear)
open Assign (indexKey)
variable {S : Type}

def span (w : Window) (lo hi : Nat) : Span :=
  ⟨w.skip + lo,w.skip + hi,w.length,w.descending⟩

def Plain (ops : Ops S) := ∃ calls box convert, ops = ordinary calls box convert

def skipped (q : Query S) (h : Heap S) (lo hi : Nat) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ q.window.count ∧ q.window.length ≤ Arrays.maxLength ∧
    q.method ≠ .includes) &&
    (decide (lo = hi) || clear (span q.window lo hi) h q.receiver h.nodes.length)

variable {q : Query S} {h : Heap S} {lo hi pos : Nat} {w : Window}

theorem position_index (small : pos < w.count) :
    (span w lo hi).position (w.index pos) = w.skip + pos := by
  change (if w.descending then w.length - (w.index pos + 1) else w.index pos) = _
  unfold Window.index Window.count
  cases back : w.descending
  · rfl
  · change w.length - (w.length - w.skip - (pos+1) + 1) = w.skip + pos
    have size : w.skip+(pos+1) ≤ w.length := by
      rw [Nat.add_succ,Nat.add_comm w.skip]
      exact Nat.lt_sub_iff_add_lt.mp small
    rw [Nat.sub_sub w.length w.skip,← Nat.sub_sub,Nat.sub_sub_self size]
    rw [← Nat.add_assoc,Nat.add_sub_cancel]

theorem inside (bound : w.length ≤ Arrays.maxLength) (limit : hi ≤ w.count)
    (lower : lo ≤ pos) (upper : pos < hi) :
    (span w lo hi).outside (indexKey (w.index pos)) ≠ true := by
  have small := Nat.lt_of_lt_of_le upper limit
  have valid : w.index pos < w.length := Window.within small
  rw [Span.outside,Arrays.indexKey_parses (Nat.lt_of_lt_of_le valid bound)]
  dsimp only
  rw [position_index small]
  intro yes
  rcases of_decide_eq_true yes with high|early|late
  · exact Nat.not_le_of_lt valid high
  · exact Nat.not_lt_of_le (Nat.add_le_add_left lower w.skip) early
  · exact Nat.not_le_of_lt (Nat.add_lt_add_left upper w.skip) late

theorem probe_missing (base : Plain q.ops) (ok : skipped q h lo hi = true)
    (lower : lo ≤ pos) (upper : pos < hi) :
    q.atPosition h pos = some (.normal none,h) := by
  obtain ⟨calls,box,convert,same⟩ := base
  obtain ⟨limits,free⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,limit,bound,kind⟩ := of_decide_eq_true limits
  have ne : decide (lo = hi) = false := by
    rw [decide_eq_false_iff_not]
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt lower upper)
  rw [ne,Bool.false_or] at free
  have absent := (ArrayCallback.Gap.missing free (inside bound limit lower upper)).run
  rw [Query.atPosition,same]
  apply ArraySearch.missing kind
  change (search h q.receiver _ h.nodes.length).map _ = _
  rw [absent]
  rfl

end JsProof.Objects.ArraySearch.Gap
