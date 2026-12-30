import ObjectArraySortOrder

/-!
Unicode locale identifier order on lowercase ASCII, using the shared
UTF-16 comparator. Inserting from the right retains the leftmost record
when two compared keys are equal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open ArraySort (lex lex_trans lex_total lex_antisymm)

variable {α : Type} (key : α → Text)

def insert (x : α) : List α → List α
  | [] => [x]
  | y::ys =>
    if key x = key y then x::ys
    else if lex (key x) (key y) then x::y::ys
    else y::insert x ys

def sort : List α → List α
  | [] => []
  | x::xs => insert key x (sort xs)

def lookup (k : Text) : List α → Option α
  | [] => none
  | x::xs => if key x = k then some x else lookup k xs

def Before (x y : α) := lex (key x) (key y) = true ∧ key x ≠ key y

variable {key} {x y z : α} {xs : List α}

theorem trans (a : Before key x y) (b : Before key y z) : Before key x z := by
  refine ⟨lex_trans a.1 b.1,?_⟩
  intro eq
  exact a.2 (lex_antisymm a.1 (eq.symm ▸ b.1))

theorem first_insert (k : Text) (x : α) (xs : List α) :
    lookup key k (insert key x xs) = if key x = k then some x else lookup key k xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [insert]
    split
    next same =>
      rw [lookup,lookup,same]
      by_cases eq : key y = k
      · rw [ite_eq_left eq,ite_eq_left eq]
      · rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right eq]
    next diff =>
      split
      next => rfl
      next =>
        rw [lookup,lookup,ih]
        by_cases eq : key x = k
        · have ne : key y ≠ k := fun e => diff (eq.trans e.symm)
          rw [ite_eq_right ne,ite_eq_left eq,ite_eq_left eq]
        · rw [ite_eq_right eq,ite_eq_right eq]

theorem first (k : Text) (xs : List α) :
    lookup key k (sort key xs) = lookup key k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sort,first_insert,ih]; rfl

theorem inserted {a : α} (member : a ∈ insert key x xs) : a = x ∨ a ∈ xs := by
  induction xs with
  | nil => exact .inl (List.mem_singleton.mp member)
  | cons y ys ih =>
    rw [insert] at member
    split at member
    next =>
      rcases List.mem_cons.mp member with eq|inTail
      · exact .inl eq
      · exact .inr (.tail _ inTail)
    next =>
      split at member
      next => exact List.mem_cons.mp member
      next =>
        rcases List.mem_cons.mp member with rfl|inTail
        · exact .inr (.head _)
        rcases ih inTail with eq|old
        · exact .inl eq
        · exact .inr (.tail _ old)

theorem insert_ordered (x : α) (sorted : xs.Pairwise (Before key)) :
    (insert key x xs).Pairwise (Before key) := by
  induction xs with
  | nil => exact .cons (by intro _ bad;cases bad) .nil
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    rw [insert]
    split
    next same =>
      refine .cons ?_ tail
      intro z mem
      unfold Before
      rw [same]
      exact head _ mem
    next diff =>
      split
      next le =>
        have lt : Before key x y := ⟨le,diff⟩
        refine .cons ?_ sorted
        intro z mem
        rcases List.mem_cons.mp mem with rfl|inTail
        · exact lt
        exact trans lt (head _ inTail)
      next gt =>
        refine .cons ?_ (ih tail)
        intro z mem
        rcases inserted mem with rfl|inTail
        · exact ⟨(lex_total ..).resolve_left gt,Ne.symm diff⟩
        exact head _ inTail

theorem ordered (key : α → Text) (xs : List α) : (sort key xs).Pairwise (Before key) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact insert_ordered x ih

structure Normal (key : α → Text) (raw result : List α) : Prop where
  sequence : result.Pairwise (Before key)
  preserved : ∀ code, lookup key code result = lookup key code raw

theorem normal (key : α → Text) (xs : List α) : Normal key xs (sort key xs) :=
  ⟨ordered key xs,fun _ => first _ _⟩

theorem fixed (order : xs.Pairwise (Before key)) : sort key xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have data := List.pairwise_cons.mp order
    rw [sort,ih data.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have before := data.1 y (.head _)
      rw [insert,ite_eq_right before.2,ite_eq_left before.1]

theorem idempotent (key : α → Text) (xs : List α) : sort key (sort key xs) = sort key xs :=
  fixed (ordered key xs)

theorem noRepeatedKey (xs : List α) : ((sort key xs).map key).Nodup := by
  have h := ordered key xs
  generalize sort key xs = out at *
  induction h with
  | nil => exact .nil
  | @cons x ys head _ ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro bad
    have absent : ∀ as : List α, (∀ y ∈ as, Before key x y) → key x ∉ as.map key := by
      intro as
      induction as with
      | nil => intro _ impossible; cases impossible
      | cons y ys ih =>
        intro h mem
        rcases List.mem_cons.mp mem with eq|more
        · exact (h _ (.head _)).2 eq
        exact ih (fun z hit => h z (.tail _ hit)) more
    exact absent ys head bad

end JsProof.Objects.Intl.TagOrder
