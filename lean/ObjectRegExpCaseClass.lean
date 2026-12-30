import ObjectRegExpSimpleCase
import ObjectRegExpUnicode

/-! A class for Unicode + ignoreCase can be specialized to the subject
alphabet. Preserve the test at every point in that alphabet, hence
the same cursor and continuation at every suffix. No expected match
participates in specialization. Inversion follows canonicalization. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSimple
open RegExpCore (Class Member Cursor Continue)
open Values (Text)

inductive Atom where
  | literal (point : Nat)
  | word
  deriving Repr, Lean.ToExpr, DecidableEq

def word (e : Edition) (n : Nat) :=
  Strings.WordPattern.word n || Strings.WordPattern.word (fold e n)

theorem word_restricted (e : Edition) (ok : RegExpFold.Allowed n) :
    word e n = RegExpFold.word .unicode true n := by
  unfold word
  rw [restricted e ok]
  rfl

def Atom.accepts (e : Edition) (n : Nat) : Atom → Bool
  | .literal k => decide (fold e n = fold e k)
  | .word => RegExpSimple.word e n

structure Spec where
  atom : Atom
  inverted : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Spec.accepts (s : Spec) (e : Edition) (n : Nat) :=
  if s.inverted then !s.atom.accepts e n else s.atom.accepts e n

def Spec.negated (s : Spec) : Spec := {s with inverted := !s.inverted}

theorem complement (s : Spec) (e : Edition) (n : Nat) :
    s.negated.accepts e n = !s.accepts e n := by
  cases s with
  | mk a inv => cases inv <;> simp only [Spec.negated, Spec.accepts, Bool.not_true,
      Bool.not_false, Bool.not_not, ↓reduceIte, Bool.false_eq_true]

def members (test : Nat → Bool) : List Nat → List Member
  | [] => []
  | c :: cs => if test c then .atom (.literal c) :: members test cs else members test cs

def compiled (test : Nat → Bool) (xs : List Nat) : Class := ⟨members test xs,false⟩

theorem head (test : Nat → Bool) (c n : Nat) (xs : List Nat) :
    (compiled test (c :: xs)).accepts false n =
      ((test c && decide (n = c)) || (compiled test xs).accepts false n) := by
  unfold compiled
  rw [members]
  cases test c with
  | false => rfl
  | true =>
    change ((decide (n = c) || false) || _) = (decide (n = c) || _)
    rw [Bool.or_false]
    rfl

theorem miss (test : Nat → Bool) (no : test n = false) (xs : List Nat) :
    (compiled test xs).accepts false n = false := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [head,ih,Bool.or_false]
    by_cases eq : n = c
    · subst c; rw [no,Bool.false_and]
    · rw [decide_eq_false eq,Bool.and_false]

theorem represented (test : Nat → Bool) (hit : n ∈ xs) :
    (compiled test xs).accepts false n = test n := by
  cases yes : test n with
  | false => exact miss test yes xs
  | true =>
    induction hit with
    | head tail => rw [head,yes,decide_eq_true (Eq.refl n),Bool.true_and,Bool.true_or]
    | tail c hit ih => rw [head,ih,Bool.or_true]

def alphabet (s : Text) := RegExpUnicode.points (Strings.Iteration.split s)

def code (e : Edition) (a : Spec) (s : Text) : RegExpCore.Code :=
  ⟨.one (compiled (a.accepts e) (alphabet s)),0,false,false,false⟩

theorem specialized (e : Edition) (a : Spec) (s : Text) (x : Cursor) (k : Continue)
    (inside : ∀ u ∈ x.rest, u ∈ alphabet s) :
    RegExpCore.compile false (code e a s).pattern x k =
      RegExpCore.character (a.accepts e) x k := by
  cases x with
  | mk i rest caps =>
    cases rest with
    | nil => rfl
    | cons u us =>
      have exactTest := represented (a.accepts e) (inside u (.head _))
      unfold code
      simp only [RegExpCore.compile,RegExpCore.character,exactTest]

end JsProof.Objects.RegExpSimple
