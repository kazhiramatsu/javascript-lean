import RegExpEmojiEntry

/-! Boolean acceptance for /^\p{P}+$/v. There are no capture side
effects and each atom consumes between one and ten code points. A
witness gives a possible ordered segmentation of the complete input.
A negative certificate rules out every legal first word, recursively.
An exhausted search budget is inconclusive and never proves rejection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace JsProof.RegExp.Emoji

inductive Run (e : Edition) (p : Category) : List Nat → Prop where
  | done : Run e p []
  | next : Member e p w → Run e p xs → Run e p (w ++ xs)

def Matches (e : Edition) (p : Category) (xs : List Nat) : Prop :=
  xs ≠ [] ∧ Run e p xs

theorem Run.append {e : Edition} {p : Category} {xs ys : List Nat}
    (a : Run e p xs) (b : Run e p ys) : Run e p (xs ++ ys) := by
  induction a with
  | done => exact b
  | next first _ ih =>
    rw [List.append_assoc]
    exact .next first ih

theorem singleton (ok : Member e p w) : Matches e p w := by
  refine ⟨?_,?_⟩
  · exact List.ne_nil_of_length_pos ok.1.1
  · have step := Run.next ok .done
    rw [List.append_nil] at step
    exact step

def widths (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f (n+1) && widths f n

theorem width {f : Nat → Bool} {n m : Nat} (ok : widths f n = true)
    (pos : 0 < m) (fit : m ≤ n) : f m = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_ge fit pos)
  | succ n ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.eq_or_lt_of_le fit with
    | inl eq => rw [eq];exact yes
    | inr lt => exact ih rest (Nat.le_of_lt_succ lt)

def reject (e : Edition) (p : Category) : Nat → List Nat → Bool
  | 0,_ => false
  | fuel+1,xs => !xs.isEmpty && widths (fun k =>
    if k ≤ xs.length ∧ member e p (xs.take k) = true then reject e p fuel (xs.drop k) else true) 10

theorem rejected {e : Edition} {p : Category} {xs : List Nat} {fuel : Nat}
    (ok : reject e p fuel xs = true) : ¬Run e p xs := by
  induction fuel generalizing xs with
  | zero => cases ok
  | succ fuel ih =>
    intro trace
    cases trace with
    | done => cases ok
    | @next w tail first rest =>
      rw [reject] at ok
      obtain ⟨_,bounds⟩ := Bool.and_eq_true_iff.mp ok
      have bad := width bounds first.1.1 first.1.2
      rw [List.take_left,List.drop_left] at bad
      have fits : w.length ≤ (w ++ tail).length := by
        rw [List.length_append];exact Nat.le_add_right _ _
      rw [ite_eq_left ⟨fits,membership.mpr first⟩] at bad
      exact ih bad rest

theorem no_match (ok : reject e p fuel xs = true) : ¬ Matches e p xs :=
  fun ran => rejected ok ran.2

theorem unblocked {f : Nat → Bool} {n : Nat} (ok : widths f n = false) :
    ∃ k, 0 < k ∧ k ≤ n ∧ f k = false := by
  induction n with
  | zero => cases ok
  | succ n ih =>
    rw [widths] at ok
    cases yes : f (n+1) with
    | false => exact ⟨n+1,Nat.zero_lt_succ _,Nat.le_refl _,yes⟩
    | true =>
      rw [yes,Bool.true_and] at ok
      obtain ⟨k,lo,hi,fail⟩ := ih ok
      exact ⟨k,lo,Nat.le_succ_of_le hi,fail⟩

theorem succeeded {fuel : Nat} {xs : List Nat} {e : Edition} {p : Category}
    (limit : xs.length ≤ fuel) (ok : reject e p fuel xs = false) : Run e p xs := by
  induction fuel generalizing xs with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero limit
    have nil := List.eq_nil_of_length_eq_zero eq
    rw [nil]
    exact .done
  | succ fuel ih =>
    cases xs with
    | nil => exact .done
    | cons x xs =>
      rw [reject] at ok
      change (true && _) = false at ok
      rw [Bool.true_and] at ok
      obtain ⟨k,lo,_,found⟩ := unblocked ok
      split at found
      next hit =>
        have shorter : ((x :: xs).drop k).length ≤ fuel := by
          rw [List.length_drop]
          exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans limit (Nat.add_le_add_left lo _))
        have ran := Run.next (membership.mp hit.2) (ih shorter found)
        rw [List.take_append_drop] at ran
        exact ran
      next => cases found

def test (e : Edition) (p : Category) (xs : List Nat) :=
  !xs.isEmpty && !(reject e p xs.length xs)

theorem test_iff : test e p xs = true ↔ Matches e p xs := by
  constructor
  · intro ok
    obtain ⟨ne,ran⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨(by intro eq;rw [eq] at ne;cases ne),
      succeeded (Nat.le_refl _) ((Bool.not_eq_true' _).mp ran)⟩
  · intro good
    unfold test
    have ne : xs.isEmpty = false := by
      cases xs with
      | nil => exact False.elim (good.1 rfl)
      | cons => rfl
    rw [ne]
    cases h : reject e p xs.length xs with
    | false => rfl
    | true => exact False.elim (no_match h good)

end JsProof.RegExp.Emoji
