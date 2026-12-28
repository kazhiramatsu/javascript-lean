import ObjectRegExpEntry

/-! ECMA-262 (2025) §§22.2.2.4–4.1. Non-Unicode assertions at
an input position. A retry, a repetition or a sticky cursor must
still consult the original input for the preceding code unit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text)
open RegExpCore (Cursor Matcher Forward Before)

inductive Mark where
  | line (last : Bool)
  | word (positive : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def previous (s : Text) (i : Nat) :=
  match i with
  | 0 => none
  | n+1 => (s.drop n).head?

def lineBreak : Option Nat → Bool
  | none => false
  | some c => !(RegExpUnit.Atom.dot false).accept c

def isWord : Option Nat → Bool
  | none => false
  | some c => Strings.WordPattern.word c

def boundary (s : Text) (x : Cursor) :=
  isWord (previous s x.index) != isWord x.rest.head?

def Mark.accept (s : Text) (multi : Bool) (x : Cursor) : Mark → Bool
  | .line false => x.index == 0 || (multi && lineBreak (previous s x.index))
  | .line true => x.rest.isEmpty || (multi && lineBreak x.rest.head?)
  | .word positive => boundary s x == positive

def Mark.matcher (s : Text) (multi : Bool) (a : Mark) : Matcher := fun x k =>
  if a.accept s multi x then k x else none

theorem Mark.forward (s : Text) (multi : Bool) (a : Mark) :
    Forward (a.matcher s multi) := by
  constructor
  · intro x k z ok
    rw [matcher] at ok
    split at ok
    · exact ⟨x,.refl x,ok⟩
    · cases ok
  · intro x k t same
    rw [matcher,matcher,same x (.refl x)]

theorem previous_at (pre : Text) (u : Nat) (tail : Text) :
    previous (pre ++ u :: tail) (pre.length+1) = some u := by
  rw [previous,List.drop_left];rfl

theorem line_units :
    [10,13,8232,8233].map (fun c => lineBreak (some c)) = [true,true,true,true] := rfl

theorem line_previous (pre : Text) (u : Nat) (tail : Text) (cs : List (Nat × Text)) :
    let x := Cursor.mk (pre.length+1) tail cs
    (Mark.line false).accept (pre ++ u :: tail) true x = lineBreak (some u) := by
  dsimp only [Mark.accept]
  rw [previous_at];rfl

theorem word_sides (pre : Text) (u v : Nat) (tail : Text)
    (cs : List (Nat × Text)) (multi : Bool) :
    let s := pre ++ u :: v :: tail
    let x := Cursor.mk (pre.length+1) (v :: tail) cs
    (Mark.word true).accept s multi x = (isWord (some u) != isWord (some v)) ∧
      (Mark.word false).accept s multi x = (isWord (some u) == isWord (some v)) := by
  dsimp only [Mark.accept,boundary,List.head?]
  rw [previous_at]
  cases isWord (some u) <;> cases isWord (some v) <;> exact ⟨rfl,rfl⟩

theorem ends (s : Text) (cs : List (Nat × Text)) (multi : Bool) :
    (Mark.line false).accept s multi ⟨0,s,cs⟩ = true ∧
      (Mark.line true).accept s multi ⟨s.length,[],cs⟩ = true := ⟨rfl,rfl⟩

theorem complementary (s : Text) (multi : Bool) (x : Cursor) :
    (Mark.word false).accept s multi x = !(Mark.word true).accept s multi x := by
  rw [Mark.accept,Mark.accept]
  cases boundary s x <;> rfl

end JsProof.Objects.RegExpContext
