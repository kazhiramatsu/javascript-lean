import ObjectStringNormalizeDecomposition

/-! UAX #15 canonical ordering. Insertion uses only adjacent swaps of
out-of-order nonstarters. Equal classes keep their relative order and
a starter never crosses any code point. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Casing (Points Bounded bounded_cons)

def Moves (a b : Nat) := 0 < ccc b ∧ ccc b < ccc a

instance (a b : Nat) : Decidable (Moves a b) := inferInstanceAs (Decidable (_ ∧ _))

theorem equal_stable (h : ccc a = ccc b) : ¬Moves a b :=
  fun bad => (Nat.not_lt_of_ge (Nat.le_of_eq h)) bad.2

theorem starter_stable (h : ccc a = 0) : ¬Moves a b ∧ ¬Moves b a := by
  constructor
  · intro bad
    exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq h) (Nat.zero_le _))) bad.2
  · intro bad
    exact (Nat.not_lt_of_ge (Nat.le_of_eq h)) bad.1

def place (c : Nat) : Points → Points
  | [] => [c]
  | x :: xs => if Moves c x then x :: place c xs else c :: x :: xs

def order : Points → Points
  | [] => []
  | x :: xs => place x (order xs)

inductive Adjacent : Points → Points → Prop where
  | swap : Moves a b → Adjacent (a :: b :: rest) (b :: a :: rest)
  | later : Adjacent left right → Adjacent (c :: left) (c :: right)

inductive Swaps : Points → Points → Prop where
  | refl : Swaps start start
  | next : Adjacent left mid → Swaps mid right → Swaps left right

inductive Placed (c : Nat) : Points → Points → Prop where
  | last : Placed c [] [c]
  | before : ¬Moves c x → Placed c (x :: rest) (c :: x :: rest)
  | after : Moves c x → Placed c rest out → Placed c (x :: rest) (x :: out)

inductive Reordered : Points → Points → Prop where
  | nil : Reordered [] []
  | cons : Reordered rest mid → Placed c mid out → Reordered (c :: rest) out

def Front (c : Nat) : Points → Prop
  | [] => True
  | x :: _ => ¬Moves c x

def Canonical : Points → Prop
  | [] => True
  | c :: rest => Front c rest ∧ Canonical rest

variable {xs ys zs : Points} {x y c : Nat}

theorem placed (c : Nat) (xs : Points) : Placed c xs (place c xs) := by
  induction xs with
  | nil => exact .last
  | cons x xs ih =>
    rw [place]
    split
    next h => exact .after h ih
    next h => exact .before h

theorem Placed.exact (hit : Placed c xs ys) : place c xs = ys := by
  induction hit with
  | last => rfl
  | before no => rw [place,ite_eq_right no]
  | after yes _ ih => rw [place,ite_eq_left yes,ih]

theorem reordered (xs : Points) : Reordered xs (order xs) := by
  induction xs with
  | nil => exact .nil
  | cons c _ ih => exact .cons ih (placed c _)

theorem Reordered.exact (hit : Reordered xs ys) : order xs = ys := by
  induction hit with
  | nil => rfl
  | cons _ p ih => rw [order,ih,p.exact]

theorem order_iff : order xs = ys ↔ Reordered xs ys :=
  ⟨fun eq => eq ▸ reordered xs,Reordered.exact⟩

theorem Swaps.trans (a : Swaps xs ys) (b : Swaps ys zs) : Swaps xs zs := by
  induction a with
  | refl => exact b
  | next first _ ih => exact .next first (ih b)

theorem Swaps.keep (p : Swaps xs ys) : Swaps (c :: xs) (c :: ys) := by
  induction p with
  | refl => exact .refl
  | next first _ ih => exact .next (.later first) ih

theorem Placed.swaps (p : Placed c xs ys) : Swaps (c :: xs) ys := by
  induction p with
  | last | before => exact .refl
  | after yes _ ih => exact .next (.swap yes) ih.keep

theorem Reordered.swaps (hit : Reordered xs ys) : Swaps xs ys := by
  induction hit with
  | nil => exact .refl
  | cons _ p ih => exact ih.keep.trans p.swaps

theorem Placed.front (p : Placed c xs ys) (no : ¬Moves x c) (old : Front x xs) :
    Front x ys := by
  cases p with
  | last | before => exact no
  | after => exact old

theorem Placed.canonical (p : Placed c xs ys) (old : Canonical xs) : Canonical ys := by
  induction p with
  | last => exact ⟨trivial,trivial⟩
  | before no => exact ⟨no,old⟩
  | after yes p ih =>
    change Front _ _ ∧ Canonical _ at old
    exact ⟨p.front (fun bad => Nat.not_lt_of_ge (Nat.le_of_lt yes.2) bad.2) old.1,
      ih old.2⟩

theorem Reordered.canonical (hit : Reordered xs ys) : Canonical ys := by
  induction hit with
  | nil => exact trivial
  | cons _ p ih => exact p.canonical ih

theorem Canonical.fixed (ok : Canonical xs) : order xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Canonical] at ok
    rw [order,ih ok.2]
    cases xs with
    | nil => rfl
    | cons => rw [place,ite_eq_right ok.1]

theorem Adjacent.bounded (step : Adjacent xs ys) (small : Bounded xs) : Bounded ys := by
  induction step with
  | swap =>
    rw [bounded_cons,bounded_cons] at small ⊢
    exact ⟨small.2.1,small.1,small.2.2⟩
  | later _ ih =>
    rw [bounded_cons] at small ⊢
    exact ⟨small.1,ih small.2⟩

theorem Swaps.bounded (steps : Swaps xs ys) (small : Bounded xs) : Bounded ys := by
  induction steps with
  | refl => exact small
  | next first _ ih => exact ih (first.bounded small)

theorem Adjacent.terminal (step : Adjacent xs ys) (done : Terminal compat xs) :
    Terminal compat ys := by
  induction step with
  | swap =>
    cases done with
    | cons a more =>
      cases more with
      | cons b tail => exact .cons b (.cons a tail)
  | later _ ih =>
    cases done with
    | cons hit old => exact .cons hit (ih old)

theorem Swaps.terminal (steps : Swaps xs ys) (done : Terminal compat xs) :
    Terminal compat ys := by
  induction steps with
  | refl => exact done
  | next first _ ih => exact ih (first.terminal done)

end JsProof.Objects.Strings.Normalization
