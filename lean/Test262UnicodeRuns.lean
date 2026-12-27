import Test262UnicodeData

/-!
A run carries its first code point and the distance to its last.
Certificates describe the decoded identifiers. The source check is separate.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode

def scalar (n : Nat) : Prop :=
  n ≤ 0x10ffff ∧ (n < 0xd800 ∨ 0xe000 ≤ n)

/-- Successive names must be distinct even when used as private fields. -/
inductive Ordered (table : Ranges) : Nat → List Nat → Prop where
  | nil {floor} : Ordered table floor []
  | cons {floor n ns} : floor ≤ n → scalar n → table.contains n = true →
      Ordered table (n+1) ns → Ordered table floor (n::ns)

variable {table : Ranges} {floor i j n : Nat} {ns : List Nat}

theorem Ordered.lower (h : Ordered table i ns) (le : floor ≤ i) : Ordered table floor ns := by
  cases h with
  | nil => exact .nil
  | cons atLeast valid ok rest => exact .cons (Nat.le_trans le atLeast) valid ok rest

theorem Ordered.member (h : Ordered table floor ns) (mem : n ∈ ns) :
    floor ≤ n ∧ scalar n ∧ table.contains n = true := by
  induction h with
  | nil => cases mem
  | cons le valid ok _ ih =>
    cases mem with
    | head => exact ⟨le,valid,ok⟩
    | tail _ m =>
      have t := ih m
      exact ⟨Nat.le_trans le (Nat.le_of_lt t.1), t.2⟩

theorem Ordered.unique (h : Ordered table floor ns) : ns.Nodup := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ rest ih =>
    exact List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _ (rest.member m).1, ih⟩

abbrev Runs := List (Nat × Nat)

def consecutive : Nat → Nat → List Nat → List Nat
  | _, 0, tail => tail
  | lo, count+1, tail => lo :: consecutive (lo+1) count tail

def expand : Runs → List Nat
  | [] => []
  | (a,d) :: tail => consecutive a (d+1) (expand tail)

def checkRuns (table : Ranges) : Nat → Runs → Bool
  | _, [] => true
  | bound, (a,d) :: rest =>
    let b := a+d
    decide (bound ≤ a ∧ b ≤ 0x10ffff ∧ (b < 0xd800 ∨ 0xe000 ≤ a)) &&
      (table.covers a b && checkRuns table (b+1) rest)

private theorem consecutive_ordered (a count : Nat)
    (every : ∀ m, a ≤ m → m < a + count → scalar m ∧ table.contains m = true)
    (tail : Ordered table (a + count) ns) :
    Ordered table a (consecutive a count ns) := by
  induction count generalizing a with
  | zero => exact tail
  | succ count ih =>
    have first := every a (Nat.le_refl a) (Nat.lt_succ_of_le (Nat.le_add_right a count))
    apply Ordered.cons (Nat.le_refl _) first.1 first.2
    apply ih
    · intro m le lt
      rw [Nat.succ_add] at lt
      exact every m (Nat.le_of_lt le) lt
    · rw [Nat.succ_add]
      exact tail

theorem checkRuns_sound {runs : Runs} (ok : checkRuns table floor runs = true) :
    Ordered table floor (expand runs) := by
  induction runs generalizing floor with
  | nil => exact .nil
  | cons step rest ih =>
    obtain ⟨a,d⟩ := step
    have ⟨valid,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨le,hi,gap⟩ := of_decide_eq_true valid
    have ⟨cover,more⟩ := Bool.and_eq_true_iff.mp next
    apply Ordered.lower _ le
    apply consecutive_ordered
    · intro m am mb
      have upper : m ≤ a+d := Nat.le_of_lt_succ mb
      refine ⟨⟨Nat.le_trans upper hi, ?_⟩, Ranges.covers_sound cover am upper⟩
      cases gap with
      | inl h => exact .inl (Nat.lt_of_le_of_lt upper h)
      | inr h => exact .inr (Nat.le_trans h am)
    · exact ih more

end JsProof.Test262.Unicode
