import ObjectRegExpUnit
import Test262NumericText

/-! ECMA-262 (2025) §§22.2.2.1–3. Forward non-Unicode matching
uses a UTF-16 suffix and its start index. The capture association list
implements fresh copies of [[Captures]]. Every successful match passed
to a continuation has consumed a prefix of the initial suffix. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text)

structure Cursor where
  index : Nat
  rest : Text
  captures : List (Nat × Text) := []
  deriving Repr, Lean.ToExpr, DecidableEq

def Cursor.slot (x : Cursor) (i : Nat) :=
  (x.captures.find? (fun p => p.1 == i)).map Prod.snd

def Cursor.clear (x : Cursor) (names : List Nat) : Cursor :=
  {x with captures := x.captures.filter (fun p => !names.contains p.1)}

def Cursor.advance (x : Cursor) (tail : Text) : Cursor := {x with index := x.index+1,rest := tail}

def Cursor.substring (x y : Cursor) := x.rest.take (y.index-x.index)

def Cursor.store (x : Cursor) (i : Nat) (y : Cursor) : Cursor :=
  {y with captures := (i,x.substring y) :: y.captures}

def Before (x y : Cursor) : Prop :=
  ∃ s : Text, x.rest = s ++ y.rest ∧ y.index = x.index + s.length

variable {x y z : Cursor}

theorem Before.refl (x : Cursor) : Before x x := ⟨[],rfl,rfl⟩

theorem Before.clear (x : Cursor) (names : List Nat) : Before x (x.clear names) := ⟨[],rfl,rfl⟩

theorem Before.store (x : Cursor) (i : Nat) (y : Cursor) : Before y (x.store i y) :=
  ⟨[],rfl,rfl⟩

theorem Before.trans (a : Before x y) (b : Before y z) : Before x z := by
  obtain ⟨s,old,left⟩ := a
  obtain ⟨t,rest,right⟩ := b
  exact ⟨s ++ t,by rw [old,rest,List.append_assoc],
    by rw [right,left,List.length_append,Nat.add_assoc]⟩

theorem Before.remaining (a : Before x y) : y.rest.length ≤ x.rest.length := by
  obtain ⟨s,eq,_⟩ := a
  rw [eq,List.length_append]
  exact Nat.le_add_left _ _

theorem Before.shorter (a : Before x y) (ne : y.index ≠ x.index) :
    y.rest.length < x.rest.length := by
  obtain ⟨s,eq,ix⟩ := a
  cases s with
  | nil => exact False.elim (ne ix)
  | cons =>
    rw [eq,List.length_append,List.length_cons,Nat.succ_add]
    exact Nat.lt_succ_of_le (Nat.le_add_left _ _)

theorem Before.bounded (a : Before x y) :
    x.index ≤ y.index ∧ y.index + y.rest.length = x.index + x.rest.length := by
  obtain ⟨s,old,ix⟩ := a
  rw [ix,old,List.length_append,Nat.add_assoc]
  exact ⟨Nat.le_add_right _ _,rfl⟩

theorem Before.consumed (a : Before x y) :
    x.substring y ++ y.rest = x.rest ∧ (x.substring y).length = y.index-x.index := by
  obtain ⟨s,old,ix⟩ := a
  unfold Cursor.substring
  rw [old,ix,Nat.add_sub_cancel_left,List.take_left]
  exact ⟨rfl,rfl⟩

theorem Cursor.stored (x y : Cursor) (i : Nat) :
    (x.store i y).slot i = some (x.substring y) := by
  simp only [slot,store,List.find?_cons,show (i == i) = true from Nat.beq_refl i,Option.map]

abbrev Answer := Option Cursor
abbrev Continue := Cursor → Answer
abbrev Matcher := Cursor → Continue → Answer

structure Forward (m : Matcher) : Prop where
  success : ∀ x k z, m x k = some z → ∃ y, Before x y ∧ k y = some z
  congruent : ∀ x k t, (∀ y, Before x y → k y = t y) → m x k = m x t

def epsilon : Matcher := fun x k => k x

def either (m n : Matcher) : Matcher := fun x k => m x k <|> n x k

def sequence (m n : Matcher) : Matcher := fun x k => m x (fun y => n y k)

def capture (i : Nat) (m : Matcher) : Matcher := fun x k => m x (fun y => k (x.store i y))

theorem empty_forward : Forward epsilon :=
  ⟨fun x _ _ ok => ⟨x,.refl x,ok⟩,fun x _ _ agree => agree x (.refl x)⟩

variable {m n : Matcher}

theorem Forward.either (a : Forward m) (b : Forward n) : Forward (either m n) := by
  constructor
  · intro x k z ok
    rw [RegExpCore.either] at ok
    cases left : m x k with
    | none => rw [left] at ok;exact b.success x k z ok
    | some hit =>
      rw [left] at ok
      cases ok
      exact a.success x k _ left
  · intro x k t agree
    rw [RegExpCore.either,RegExpCore.either,a.congruent x k t agree,b.congruent x k t agree]

theorem Forward.sequence (a : Forward m) (b : Forward n) : Forward (sequence m n) := by
  constructor
  · intro x k z ok
    obtain ⟨w,first,rest⟩ := a.success x (fun y => n y k) z ok
    obtain ⟨y,last,hit⟩ := b.success w k z rest
    exact ⟨y,first.trans last,hit⟩
  · intro x k t agree
    exact a.congruent x (fun y => n y k) (fun y => n y t) fun y first =>
      b.congruent y k t fun z last => agree z (first.trans last)

theorem Forward.capture (a : Forward m) (i : Nat) : Forward (capture i m) := by
  constructor
  · intro x k z ok
    obtain ⟨y,first,rest⟩ := a.success x (fun y => k (x.store i y)) z ok
    exact ⟨_,first.trans (.store x i y),rest⟩
  · intro x k t agree
    exact a.congruent x (fun y => k (x.store i y)) (fun y => t (x.store i y))
      fun y first => agree _ (first.trans (.store x i y))

end JsProof.Objects.RegExpCore
