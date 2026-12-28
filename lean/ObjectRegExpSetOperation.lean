import ObjectRegExpSetImage

/-! The two operands of a binary ClassSetExpression have the
same fixed positive width. This rules out ambiguous decompositions.
A complement is permitted only for width one. A quoted class string
is folded one point at a time before the set operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSetFold
open Values (Text)

inductive Atom where
  | property (p : Property) (negative : Bool)
  | word (xs : Text)
  deriving Lean.ToExpr

def Atom.width : Atom → Nat
  | .property .. => 1
  | .word s => s.length

def Atom.accepts (fold : Bool) : Atom → Text → Bool
  | .property p neg,[c] => if neg then !has fold c p else has fold c p
  | .property ..,_ => false
  | .word w,s => decide (w.map (canon fold) = s.map (canon fold))

def Atom.Member (fold : Bool) : Atom → Text → Prop
  | .property p neg,[c] => if neg then ¬Image p fold c else Image p fold c
  | .property ..,_ => False
  | .word w,s => w.map (canon fold) = s.map (canon fold)

theorem negative {x : Bool} {P : Prop} (h : x = true ↔ P) : (!x) = true ↔ ¬P := by
  rw [Bool.not_eq_true',← Bool.not_eq_true,h]

theorem Atom.meaning (ok : admits s = true) :
    Atom.accepts b a s = true ↔ Atom.Member b a s := by
  cases a with
  | word w => exact decide_eq_true_iff
  | property p neg =>
    cases s with
    | nil => exact ⟨fun h => (by cases h),False.elim⟩
    | cons c rest =>
      cases rest with
      | cons d tail => exact ⟨fun h => (by cases h),False.elim⟩
      | nil =>
        have valid : Allowed c := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
        cases neg with
        | false => exact membership valid
        | true => exact negative (membership valid)

inductive Expr where
  | one (a : Atom)
  | both (a b : Atom)
  | remove (a b : Atom)
  | either (a b : Atom)
  deriving Lean.ToExpr

def Expr.width : Expr → Nat
  | .one a | .both a _ | .remove a _ | .either a _ => a.width

def Expr.uniform : Expr → Bool
  | .one _ => true
  | .both a b | .remove a b | .either a b => decide (a.width = b.width)

def Expr.has (fold : Bool) (s : Text) : Expr → Bool
  | .one a => a.accepts fold s
  | .both a b => a.accepts fold s && b.accepts fold s
  | .remove a b => a.accepts fold s && !b.accepts fold s
  | .either a b => a.accepts fold s || b.accepts fold s

def Expr.Member (fold : Bool) (s : Text) : Expr → Prop
  | .one a => a.Member fold s
  | .both a b => a.Member fold s ∧ b.Member fold s
  | .remove a b => a.Member fold s ∧ ¬b.Member fold s
  | .either a b => a.Member fold s ∨ b.Member fold s

theorem Expr.meaning (ok : admits s = true) : Expr.has b s e = true ↔ Expr.Member b s e := by
  cases e with
  | one => exact Atom.meaning ok
  | both => exact Bool.and_eq_true_iff.trans (and_congr (Atom.meaning ok) (Atom.meaning ok))
  | remove =>
    exact Bool.and_eq_true_iff.trans (and_congr (Atom.meaning ok) (negative (Atom.meaning ok)))
  | either =>
    rw [has,Member,Bool.or_eq_true]
    exact or_congr (Atom.meaning ok) (Atom.meaning ok)

structure Rule where
  expr : Expr
  inverted : Bool
  anchored : Bool
  fold : Bool
  deriving Lean.ToExpr

def Rule.valid (p : Rule) :=
  p.expr.uniform && decide (0 < p.expr.width ∧ (p.inverted = true → p.expr.width = 1))

def Rule.accepts (p : Rule) (s : Text) :=
  if p.inverted then !p.expr.has p.fold s else p.expr.has p.fold s

def Rule.Member (p : Rule) (s : Text) :=
  if p.inverted then ¬p.expr.Member p.fold s else p.expr.Member p.fold s

theorem Rule.meaning (ok : admits s = true) : Rule.accepts p s = true ↔ Rule.Member p s := by
  rw [Rule.accepts,Rule.Member]
  split
  · exact negative (Expr.meaning ok)
  · exact Expr.meaning ok

theorem long_kelvin : (Expr.both (.word [83,75]) (.word [0x017f,0x212a])).Member true [115,107] ∧
    ¬ (Expr.remove (.word [83,75]) (.word [0x017f,0x212a])).Member true [115,107] :=
  ⟨⟨rfl,rfl⟩,fun h => h.2 rfl⟩

end JsProof.Objects.RegExpSetFold
