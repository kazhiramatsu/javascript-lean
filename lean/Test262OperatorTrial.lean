import Test262OperatorTable

/-!
A comparison in the loop reads named values or indexed properties.
Strict equality and SameValue differ on NaN and signed zero. A message
passed to assert.sameValue is evaluated, including Number rendering.
The diagnostic in an untaken throw branch is only parsed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable
open Values

inductive Ref where
  | scalar (name : String)
  | element (array index : String)
  deriving Lean.ToExpr

def Ref.get (s : Store) (c : Counters) : Ref → Option Number
  | .scalar name => do
    let .scalar n ← find name s | none
    return n
  | .element name counter => do
    let a ← array s name
    a.read (← find counter c)

inductive Message where
  | omitted
  | literal (text : Text)
  | numeric (value : Ref)
  | pair (before : Text) (left : Ref) (separator : Text) (right : Ref) (after : Text)
  deriving Lean.ToExpr

def fits (text : Text) : Bool := decide (text.length < 2^53)

def Message.check (s : Store) (c : Counters) : Message → Bool
  | .omitted => true
  | .literal text => fits text
  -- A numeric third argument is evaluated immediately, but the helper
  -- would only coerce it to a string on the failure path.
  | .numeric a => (a.get s c).isSome
  | .pair before a sep b after =>
    match a.get s c,b.get s c with
    | some x,some y =>
      match NumberText.render x,NumberText.render y with
      | some l,some r => fits (before ++ l ++ sep ++ r ++ after)
      | _,_ => false
    | _,_ => false

def Message.Evaluated (s : Store) (c : Counters) : Message → Prop
  | .omitted => True
  | .literal text => text.length < 2^53
  | .numeric a => ∃ x, a.get s c = some x
  | .pair before a sep b after =>
    ∃ x y, a.get s c = some x ∧ b.get s c = some y ∧
      NumericText.toNumber (NumberText.spelling x) = some (NumberText.canonical x) ∧
      NumericText.toNumber (NumberText.spelling y) = some (NumberText.canonical y) ∧
      (before ++ NumberText.spelling x ++ sep ++ NumberText.spelling y ++ after).length < 2^53

theorem Message.checked {m : Message} :
    m.check s c = true ↔ m.Evaluated s c := by
  cases m with
  | omitted => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | literal text => exact decide_eq_true_eq.to_iff
  | numeric a =>
    rw [check,Evaluated]
    cases e : a.get s c with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_,h⟩; cases h
    | some x => exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩
  | pair before a sep b after =>
    rw [check,Evaluated]
    constructor
    · intro ok
      cases left : a.get s c with
      | none => rw [left] at ok; cases ok
      | some x =>
        cases right : b.get s c with
        | none => rw [right,left] at ok; cases ok
        | some y =>
          rw [left,right] at ok
          dsimp only at ok
          cases lx : NumberText.render x with
          | none => rw [lx] at ok; cases ok
          | some l =>
            cases ry : NumberText.render y with
            | none => rw [lx,ry] at ok; cases ok
            | some r =>
              rw [lx,ry] at ok
              obtain ⟨rfl,hx⟩ := NumberText.render_iff.mp lx
              obtain ⟨rfl,hy⟩ := NumberText.render_iff.mp ry
              exact ⟨x,y,rfl,rfl,hx,hy,of_decide_eq_true ok⟩
    · rintro ⟨x,y,left,right,lx,ry,len⟩
      rw [left,right]
      dsimp only
      rw [NumberText.render_iff.mpr ⟨rfl,lx⟩,NumberText.render_iff.mpr ⟨rfl,ry⟩]
      exact decide_eq_true len

inductive Goal where
  | strict
  | same (message : Message)
  deriving Lean.ToExpr

def Goal.check (s : Store) (c : Counters) (actual expected : Number) : Goal → Bool
  | .strict => actual.strictEqual expected
  | .same msg => msg.check s c && actual.sameValue expected

def Goal.Holds (s : Store) (c : Counters) (actual expected : Number) : Goal → Prop
  | .strict => actual.strictEqual expected = true
  | .same msg => msg.Evaluated s c ∧ actual = expected

theorem Goal.iff_holds {g : Goal} :
    g.check s c x y = true ↔ g.Holds s c x y := by
  cases g with
  | strict => exact Iff.rfl
  | same m =>
    rw [check,Holds,Bool.and_eq_true,Message.checked,Number.sameValue,decide_eq_true_eq]

structure Trial where
  base : Ref
  exponent : Ref
  expected : Number
  goal : Goal
  deriving Lean.ToExpr

def Trial.check (s : Store) (c : Counters) (t : Trial) : Bool :=
  match t.base.get s c,t.exponent.get s c with
  | some x,some y =>
    match NumberExponent.run x y with
    | some n => t.goal.check s c n t.expected
    | none => false
  | _,_ => false

def Trial.Passed (s : Store) (c : Counters) (t : Trial) : Prop :=
  ∃ x y n, t.base.get s c = some x ∧ t.exponent.get s c = some y ∧
    NumberExponent.run x y = some n ∧ t.goal.Holds s c n t.expected

theorem Trial.checked {t : Trial} : t.check s c = true ↔ t.Passed s c := by
  unfold check Passed
  constructor
  · intro ok
    cases a : t.base.get s c with
    | none => rw [a] at ok; cases ok
    | some x =>
      cases b : t.exponent.get s c with
      | none => rw [a,b] at ok; cases ok
      | some y =>
        rw [a,b] at ok
        dsimp only at ok
        cases h : NumberExponent.run x y with
        | none => rw [h] at ok; cases ok
        | some n => rw [h] at ok; exact ⟨x,y,n,rfl,rfl,h,Goal.iff_holds.mp ok⟩
  · rintro ⟨x,y,n,a,b,h,eq⟩
    rw [a,b]
    dsimp only
    rw [h]
    exact Goal.iff_holds.mpr eq

theorem Trial.fixed {t : Trial} (passed : t.Passed s c) (a : t.base.get s c = some x)
    (b : t.exponent.get s c = some y) : ¬ NumberExponent.Approximation x y := by
  obtain ⟨u,v,n,bu,ev,eq,_⟩ := passed
  rw [a] at bu
  rw [b] at ev
  cases bu
  cases ev
  rw [← NumberExponent.unsupported,eq]
  exact fun h => by cases h

end JsProof.Test262.OperatorTable
