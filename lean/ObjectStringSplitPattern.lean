import ObjectStringSplit
import Test262NumericText

/-! ECMA-262 (2025) §§22.2.2.3–8 and 22.2.6.14.
One-unit, non-Unicode sticky matchers can fail at the current index,
consume one unit or consume a maximal nonempty run. Quantifiers have
no subsequent matcher that could require a shorter run. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Sticky
open Values (Text)

inductive Atom where
  | literal (unit : Nat)
  | decimal | whitespace | lowercase
  deriving Repr, Lean.ToExpr, DecidableEq

def Atom.accepts (c : Nat) : Atom → Bool
  | .literal u => decide (u = c)
  | .decimal => decide (48 ≤ c ∧ c ≤ 57)
  | .whitespace => Test262.NumericText.space c
  | .lowercase => decide (97 ≤ c ∧ c ≤ 122)

structure Rule where
  atom : Atom
  many : Bool := false
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Pattern where
  | empty
  | rule (matcher : Rule)
  deriving Repr, Lean.ToExpr, DecidableEq

def skip (r : Rule) (s : Text) :=
  if r.many then s.dropWhile r.atom.accepts else s

inductive Maximal (a : Atom) : Text → Text → Prop where
  | endText : Maximal a [] []
  | stop : a.accepts u = false → Maximal a (u :: rest) (u :: rest)
  | step : a.accepts u = true → Maximal a rest tail → Maximal a (u :: rest) tail

inductive Matched (r : Rule) : Text → Text → Prop where
  | one : r.atom.accepts u = true → r.many = false → Matched r (u :: rest) rest
  | many : r.atom.accepts u = true → r.many = true → Maximal r.atom rest tail →
      Matched r (u :: rest) tail

variable {s t : Text} {u : Nat} {r : Rule}

theorem maximal (a : Atom) (s : Text) : Maximal a s (s.dropWhile a.accepts) := by
  induction s with
  | nil => exact .endText
  | cons c s ih =>
    cases yes : a.accepts c with
    | false => rw [List.dropWhile_cons,yes];exact .stop yes
    | true => rw [List.dropWhile_cons,yes];exact .step yes ih

theorem Maximal.exact (proof : Maximal a s t) :
    s.dropWhile a.accepts = t ∧ t.length ≤ s.length := by
  induction proof with
  | endText => exact ⟨rfl,Nat.le_refl _⟩
  | stop no => rw [List.dropWhile_cons,no];exact ⟨rfl,Nat.le_refl _⟩
  | step yes _ ih =>
    rw [List.dropWhile_cons,yes]
    exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩

theorem matched (yes : r.atom.accepts u = true) (s : Text) :
    Matched r (u :: s) (skip r s) := by
  rw [skip]
  cases more : r.many with
  | false => exact .one yes more
  | true => exact .many yes more (maximal ..)

theorem Matched.exact (proof : Matched r (u :: s) t) :
    r.atom.accepts u = true ∧ skip r s = t ∧ t.length ≤ s.length := by
  cases proof with
  | one yes single =>
    rw [skip,single];exact ⟨yes,rfl,Nat.le_refl _⟩
  | many yes greedy rest =>
    rw [skip,greedy];exact ⟨yes,rest.exact⟩

end JsProof.Objects.Strings.Sticky
