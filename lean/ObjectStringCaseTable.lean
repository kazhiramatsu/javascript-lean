import Test262UnicodeRanges

/-! Unicode case mappings compress consecutive equal translations.
An alternating span contains every other input. Multi-point results
keep a literal suffix. Lookup outside the table is the identity.
The specification of membership ignores tree search directions. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Casing

abbrev Points := List Nat

inductive Table where
  | empty
  | node (lo hi base : Nat) (alternate : Bool) (tail : Points) (left right : Table)

def accepts (lo n : Nat) (alternate : Bool) :=
  if alternate then decide ((n-lo) % 2 = 0) else true

def Table.read : Table → Nat → Points
  | .empty,n => [n]
  | .node lo hi base alt tail left right,n =>
    if n < lo then left.read n else if hi < n then right.read n else
    if accepts lo n alt then (base + (n-lo)) :: tail else [n]

def Table.valid (lower upper : Nat) : Table → Bool
  | .empty => true
  | .node lo hi base _ tail left right =>
    decide (lower ≤ lo ∧ lo ≤ hi ∧ hi < upper ∧ base + (hi-lo) < 0x110000) &&
      tail.all (fun point => decide (point < 0x110000)) &&
      left.valid lower lo && right.valid (hi+1) upper

inductive Entry : Table → Nat → Points → Prop
  | here : lo ≤ n → n ≤ hi → accepts lo n alt = true →
      Entry (.node lo hi base alt tail left right) n ((base + (n-lo)) :: tail)
  | left : Entry left n points → Entry (.node lo hi base alt tail left right) n points
  | right : Entry right n points → Entry (.node lo hi base alt tail left right) n points

def Maps (t : Table) (n : Nat) (xs : Points) :=
  Entry t n xs ∨ ((∀ ys, ¬Entry t n ys) ∧ xs = [n])

variable {t : Table} {n a b : Nat} {xs : Points}

theorem Entry.locate (hit : Entry t n xs) (valid : t.valid a b = true) :
    a ≤ n ∧ n < b ∧ t.read n = xs := by
  induction hit generalizing a b with
  | here low high stride =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨al,_,hb,_⟩ := of_decide_eq_true valid.1.1.1
    refine ⟨Nat.le_trans al low,Nat.lt_of_le_of_lt high hb,?_⟩
    rw [Table.read,ite_eq_right (Nat.not_lt_of_ge low),ite_eq_right (Nat.not_lt_of_ge high),
      ite_eq_left stride]
  | left _ ih =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨_,lh,hb,_⟩ := of_decide_eq_true valid.1.1.1
    obtain ⟨low,high,eq⟩ := ih valid.1.2
    refine ⟨low,Nat.lt_trans high (Nat.lt_of_le_of_lt lh hb),?_⟩
    rw [Table.read,ite_eq_left high,eq]
  | right _ ih =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨al,lh,_,_⟩ := of_decide_eq_true valid.1.1.1
    obtain ⟨low,high,eq⟩ := ih valid.2
    have ln := Nat.le_trans lh (Nat.le_of_lt low)
    refine ⟨Nat.le_trans al ln,high,?_⟩
    rw [Table.read,ite_eq_right (Nat.not_lt_of_ge ln),ite_eq_left (Nat.lt_of_succ_le low),eq]

theorem Table.changed (ne : t.read n ≠ [n]) : Entry t n (t.read n) := by
  induction t with
  | empty => exact False.elim (ne rfl)
  | node lo hi base alt tail left right a b =>
    rw [Table.read] at ne ⊢
    split
    next lt =>
      rw [ite_eq_left lt] at ne
      exact .left (a ne)
    next ge =>
      rw [ite_eq_right ge] at ne
      split
      next gt =>
        rw [ite_eq_left gt] at ne
        exact .right (b ne)
      next le =>
        rw [ite_eq_right le] at ne
        split
        next stride => exact .here (Nat.le_of_not_lt ge) (Nat.le_of_not_lt le) stride
        next missing =>
          rw [ite_eq_right missing] at ne
          exact False.elim (ne rfl)

theorem present (t : Table) (n : Nat) (valid : t.valid a b = true) : Maps t n (t.read n) := by
  induction t generalizing a b with
  | empty => exact .inr ⟨fun _ no => (by cases no),rfl⟩
  | node lo hi base alt tail left right recL recR =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
    rw [Table.read]
    split
    next lt =>
      rcases recL valid.1.2 with hit|⟨miss,eq⟩
      · exact .inl (.left hit)
      · refine .inr ⟨?_,eq⟩
        intro ys proof
        cases proof with
        | left e => exact miss _ e
        | here low => exact Nat.not_lt_of_ge low lt
        | right e =>
          have h := (e.locate valid.2).1
          exact Nat.not_lt_of_ge (Nat.le_trans (of_decide_eq_true valid.1.1.1).2.1
            (Nat.le_of_lt h)) lt
    next ge =>
      split
      next gt =>
        rcases recR valid.2 with hit|⟨miss,eq⟩
        · exact .inl (.right hit)
        · refine .inr ⟨?_,eq⟩
          intro ys proof
          cases proof with
          | right e => exact miss _ e
          | here _ high => exact Nat.not_lt_of_ge high gt
          | left e =>
            exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt (e.locate valid.1.2).2.1)
              (of_decide_eq_true valid.1.1.1).2.1) gt
      next le =>
        split
        next stride => exact .inl (.here (Nat.le_of_not_lt ge) (Nat.le_of_not_lt le) stride)
        next missing =>
          refine .inr ⟨?_,rfl⟩
          intro ys proof
          cases proof with
          | left e => exact ge (e.locate valid.1.2).2.1
          | right e => exact le (e.locate valid.2).1
          | here _ _ hit => exact missing hit

theorem read_iff (valid : t.valid a b = true) : t.read n = xs ↔ Maps t n xs := by
  constructor
  · intro eq
    subst xs
    exact present _ _ valid
  · rintro (hit | ⟨none,rfl⟩)
    · exact (hit.locate valid).2.2
    · by_cases eq : t.read n = [n]
      · exact eq
      · exact False.elim (none _ (Table.changed eq))

def Bounded (xs : Points) := ∀ u ∈ xs, u < 0x110000

theorem bounded_cons (u : Nat) (us : Points) :
    Bounded (u :: us) ↔ u < 0x110000 ∧ Bounded us := by
  constructor
  · intro h
    exact ⟨h _ (.head _),fun v hv => h _ (.tail _ hv)⟩
  · rintro ⟨small,rest⟩ v hv
    cases hv with
    | head => exact small
    | tail _ h => exact rest _ h

theorem bounded_single (small : n < 0x110000) : Bounded [n] :=
  (bounded_cons ..).mpr ⟨small,fun _ no => (by cases no)⟩

theorem bounded_all (ok : xs.all (fun x => decide (x < 0x110000)) = true) : Bounded xs := by
  induction xs with
  | nil => intro _ no;cases no
  | cons x rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact (bounded_cons ..).mpr ⟨of_decide_eq_true ok.1,ih ok.2⟩

theorem Entry.bounded (hit : Entry t n xs) (valid : t.valid a b = true) : Bounded xs := by
  induction hit generalizing a b with
  | here _ high _ =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at valid
    have top := (of_decide_eq_true valid.1.1.1).2.2.2
    exact (bounded_cons ..).mpr ⟨Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.sub_le_sub_right high _) _) top,bounded_all valid.1.1.2⟩
  | left _ ih =>
    rw [Table.valid,Bool.and_eq_true,Bool.and_eq_true] at valid
    exact ih valid.1.2
  | right _ ih =>
    rw [Table.valid,Bool.and_eq_true] at valid
    exact ih valid.2

theorem Table.bounded (valid : t.valid a b = true) (small : n < 0x110000) :
    Bounded (t.read n) := by
  rcases present t n valid with hit | ⟨_,eq⟩
  · exact hit.bounded valid
  · rw [eq]
    exact bounded_single small

abbrev Ranges := JsProof.Test262.Unicode.Ranges

structure Data where
  lower : Table
  upper : Table
  cased : Ranges
  ignorable : Ranges

def ordered (lo hi : Nat) : Ranges → Bool
  | .empty => true
  | .node i j left right =>
    decide (lo ≤ i ∧ i ≤ j ∧ j < hi) && ordered lo i left && ordered (j+1) hi right

def Data.checked (d : Data) :=
  d.lower.valid 0 0x110000 && d.upper.valid 0 0x110000 &&
  ordered 0 0x110000 d.cased && ordered 0 0x110000 d.ignorable

end JsProof.Objects.Strings.Casing
