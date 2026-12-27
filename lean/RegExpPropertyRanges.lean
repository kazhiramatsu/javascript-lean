import RegExpProperty

/-!
Check a whole interval with one tree descent. The proof works also
for an unsorted or overlapping tree, since it follows the same branch
conditions as membership at each individual code point.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Property
open Values Test262.Unicode

def outside : Ranges → Nat → Nat → Bool
  | .empty, _, _ => true
  | .node a b left right, i, j =>
    if j < a then outside left i j
    else if b < i then decide (a ≤ i) && outside right i j
    else false

theorem outside_sound {rs : Ranges} {i j n : Nat} (ok : outside rs i j = true)
    (lo : i ≤ n) (hi : n ≤ j) : rs.contains n = false := by
  induction rs with
  | empty => rfl
  | node a b left right ihl ihr =>
    rw [outside] at ok
    rw [Ranges.contains]
    split at ok
    · next lt =>
      rw [ite_eq_left (Nat.lt_of_le_of_lt hi lt)]
      exact ihl ok
    · split at ok
      · next lt =>
        obtain ⟨lower,sub⟩ := Bool.and_eq_true_iff.mp ok
        rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true lower) lo)),
          ite_eq_left (Nat.lt_of_lt_of_le lt lo)]
        exact ihr sub
      · contradiction

def Atom.covers (a : Atom) (i j : Nat) : Bool :=
  if a.negative then outside a.table i j else a.table.covers i j

theorem Atom.covered {a : Atom} {i j n : Nat} (ok : a.covers i j = true)
    (hi : j < 0x110000) (l : i ≤ n) (r : n ≤ j) : a.accepts n := by
  refine ⟨Nat.lt_of_le_of_lt r hi,?_⟩
  rw [Atom.covers] at ok
  split at ok
  · next yes => rw [yes]; exact outside_sound ok l r
  · next no => rw [Bool.eq_false_iff.mpr no]; exact Ranges.covers_sound ok l r

/-- A range uses both endpoints, including when they are equal. -/
def consecutive : Nat → Nat → List Nat → List Nat
  | x, 0, tail => x :: tail
  | x, n+1, tail => x :: consecutive (x+1) n tail

theorem consecutive_length (x d : Nat) (tail : List Nat) :
    (consecutive x d tail).length = (d+1) + tail.length := by
  induction d generalizing x with
  | zero => rw [consecutive, List.length_cons, Nat.add_comm 1]
  | succ d ih =>
    rw [consecutive, List.length_cons, ih, Nat.succ_add (d+1) tail.length]

def separate (i j : Nat) : Prop := j < 0xdc00 ∨ 0xdc00 ≤ i

theorem consecutive_packed {a : Atom} {prev i d : Nat} {tail : List Nat}
    (safe : separate i (i + d)) (prior : ¬Text.SurrogatePair prev i)
    (all : ∀ n, i ≤ n → n ≤ i + d → a.accepts n)
    (after : Packed a (i + d) tail) :
    Packed a prev (consecutive i d tail) := by
  induction d generalizing prev i with
  | zero => exact .add prior (all i (Nat.le_refl _) (Nat.le_refl _)) after
  | succ d ih =>
    rw [consecutive]
    refine .add prior (all i (Nat.le_refl _) (Nat.le_add_right _ _)) ?_
    have eq : i + 1 + d = i + (d + 1) := by rw [Nat.succ_add, Nat.add_succ]
    have step : i + 1 ≤ i + (d + 1) := Nat.add_le_add_left (Nat.succ_pos _) _
    apply ih
    · rw [eq]
      exact safe.imp_right Nat.le_succ_of_le
    · intro pair
      cases safe with
      | inl small =>
        exact Nat.not_lt_of_ge pair.2.2.1 (Nat.lt_of_le_of_lt step small)
      | inr large => exact Nat.not_lt_of_ge large pair.2.1
    · rw [eq]
      exact fun n lo hi => all n (Nat.le_trans (Nat.le_succ _) lo) hi
    · rw [eq]; exact after

end JsProof.RegExp.Property
