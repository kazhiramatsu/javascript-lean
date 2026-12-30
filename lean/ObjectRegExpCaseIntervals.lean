import ObjectRegExpCaseClass
import ObjectRegExpRunPlus

/-! Fold every member of an interval before union and complement.
Canonicalized endpoints alone do not characterize the resulting set.
The generated finite matcher uses only the input alphabet. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCaseIntervals
open Values (Text)
open RegExpSimple (Edition fold alphabet compiled)

structure Span where
  first : Nat
  last : Nat
  deriving Lean.ToExpr

def probe (e : Edition) (target first : Nat) : Nat → Bool
  | 0 => false
  | n+1 => if fold e (first+n) = target then true else probe e target first n

theorem probe_iff : probe e k a n = true ↔
    ∃ u, a ≤ u ∧ u < a+n ∧ fold e u = k := by
  induction n with
  | zero =>
    constructor
    · intro no; cases no
    · rintro ⟨_,le,lt,_⟩;exact False.elim (Nat.not_lt_of_le le lt)
  | succ n ih =>
    rw [probe]
    split
    next eq => exact ⟨fun _ => ⟨a+n,Nat.le_add_right _ _,Nat.lt_succ_self _,eq⟩,fun _ => rfl⟩
    next no =>
      rw [ih]
      constructor
      · rintro ⟨u,le,lt,hit⟩
        exact ⟨u,le,Nat.lt_succ_of_lt lt,hit⟩
      · rintro ⟨u,le,lt,hit⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with small | eq
        · exact ⟨u,le,small,hit⟩
        · subst u; exact False.elim (no hit)

def Span.has (x : Span) (e : Edition) (c : Nat) :=
  if x.first ≤ x.last then probe e (fold e c) x.first (x.last - x.first + 1) else false

def Span.Includes (x : Span) (e : Edition) (c : Nat) :=
  ∃ u, x.first ≤ u ∧ u ≤ x.last ∧ fold e u = fold e c

theorem has_iff : Span.has x e c = true ↔ x.Includes e c := by
  unfold Span.has Span.Includes
  split
  next le =>
    rw [probe_iff,Nat.add_succ,Nat.add_sub_of_le le]
    exact ⟨fun ⟨u,lo,hi,eq⟩ => ⟨u,lo,Nat.le_of_lt_succ hi,eq⟩,
      fun ⟨u,lo,hi,eq⟩ => ⟨u,lo,Nat.lt_succ_of_le hi,eq⟩⟩
  next bad =>
    constructor
    · intro no;cases no
    · rintro ⟨u,lo,hi,eq⟩;exact False.elim (bad (Nat.le_trans lo hi))

structure Spec where
  spans : List Span
  negative : Bool
  deriving Lean.ToExpr

def Spec.member (p : Spec) (e : Edition) (c : Nat) :=
  p.spans.any fun x => x.has e c

def Spec.Includes (p : Spec) (e : Edition) (c : Nat) :=
  ∃ x ∈ p.spans, x.Includes e c

theorem union_iff {p : Spec} : p.member e c = true ↔ p.Includes e c := by
  unfold Spec.member Spec.Includes
  induction p.spans with
  | nil =>
    constructor
    · intro no;cases no
    · rintro ⟨_,no,_⟩;cases no
  | cons x xs ih =>
    rw [List.any_cons]
    cases first : x.has e c with
    | true => exact ⟨fun _ => ⟨x,.head _,has_iff.mp first⟩,fun _ => rfl⟩
    | false =>
      rw [Bool.false_or,ih]
      constructor
      · rintro ⟨y,mem,ok⟩;exact ⟨y,.tail _ mem,ok⟩
      · rintro ⟨y,mem,ok⟩
        cases mem with
        | head => rw [has_iff.mpr ok] at first;cases first
        | tail _ prior => exact ⟨y,prior,ok⟩

def Spec.test (p : Spec) (e : Edition) (c : Nat) :=
  if p.negative then !p.member e c else p.member e c

def Spec.Matches (p : Spec) (e : Edition) (c : Nat) : Prop :=
  if p.negative then ¬p.Includes e c else p.Includes e c

def Spec.part (p : Spec) (e : Edition) (s : Text) := compiled (p.test e) (alphabet s)

def Spec.code (p : Spec) (e : Edition) (s : Text) := RegExpRunPlus.code (p.part e s)

theorem represented (p : Spec) (e : Edition) (c : Nat) (mem : c ∈ alphabet s) :
    (p.part e s).accepts false c = true ↔ p.Matches e c := by
  rw [Spec.part,RegExpSimple.represented _ mem,Spec.test,Spec.Matches]
  split
  · rw [← union_iff]
    cases p.member e c <;> decide
  · exact union_iff

end JsProof.Objects.RegExpCaseIntervals
