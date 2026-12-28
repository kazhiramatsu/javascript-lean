import ObjectRegExpRepeatBudget

/-! ECMA-262 (2025) §§22.2.2.2–7. Compile a forward pattern into
a matcher with an explicit continuation. Character sets use UTF-16
code units. The optional case folding mode is restricted by the reader
and invocation rules to ASCII patterns and ASCII subjects. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open Values (Text)

inductive Member where
  | atom (a : RegExpUnit.Atom)
  | range (first last : Nat)
  | space
  | except (part : Member)
  deriving Repr, Lean.ToExpr, DecidableEq

def Member.accepts : Member → Nat → Bool
  | .atom a,u => a.accept u
  | .range l h,u => decide (l ≤ u ∧ u ≤ h)
  | .space,u => Test262.NumericText.space u
  | .except p,u => !(p.accepts u)

structure Class where
  parts : List Member
  inverted : Bool := false
  deriving Repr, Lean.ToExpr, DecidableEq

def alternate (u : Nat) :=
  if 65 ≤ u ∧ u ≤ 90 then u+32 else if 97 ≤ u ∧ u ≤ 122 then u-32 else u

def Class.accepts (c : Class) (fold : Bool) (u : Nat) :=
  let accepts := c.parts.any fun p => p.accepts u || (fold && p.accepts (alternate u))
  if c.inverted then !accepts else accepts

def character (test : Nat → Bool) : Matcher := fun x k =>
  match x.rest with
  | [] => none
  | c :: tail => if test c then k (x.advance tail) else none

def position (last : Bool) (x : Cursor) := if last then x.rest.isEmpty else x.index == 0

def anchor (last : Bool) : Matcher := fun x k =>
  if position last x then k x else none

theorem one_unit (hit : x.rest = u :: tail) : Before x (x.advance tail) :=
  ⟨[u],hit,rfl⟩

theorem character_forward (test : Nat → Bool) : Forward (character test) := by
  constructor
  · intro x k z ok
    rw [character] at ok
    split at ok
    next => cases ok
    next hit =>
      split at ok
      · exact ⟨_,one_unit hit,ok⟩
      · cases ok
  · intro x k t same
    rw [character,character]
    split
    · rfl
    next hit =>
      split
      · exact same _ (one_unit hit)
      · rfl

theorem anchor_forward (last : Bool) : Forward (anchor last) := by
  constructor
  · intro x k z ok
    rw [anchor] at ok
    split at ok
    · exact ⟨x,.refl x,ok⟩
    · cases ok
  · intro x k t same
    rw [anchor,anchor,same x (.refl x)]

inductive Pattern where
  | empty
  | position (last : Bool)
  | one (c : Class)
  | seq (first second : Pattern)
  | alt (left right : Pattern)
  | group (i : Nat) (body : Pattern)
  | times (lo : Nat) (hi : Option Nat) (greedy : Bool) (body : Pattern)
  deriving Repr, Lean.ToExpr, DecidableEq

def Pattern.slots : Pattern → List Nat
  | .empty | .position _ | .one _ => []
  | .seq p q | .alt p q => p.slots ++ q.slots
  | .group i p => i :: p.slots
  | .times _ _ _ p => p.slots

def compile (fold : Bool) : Pattern → Matcher
  | .empty => epsilon
  | .position last => anchor last
  | .one c => character (c.accepts fold)
  | .seq p q => sequence (compile fold p) (compile fold q)
  | .alt p q => either (compile fold p) (compile fold q)
  | .group i p => capture i (compile fold p)
  | .times lo hi greedy p =>
    (Repeat.mk (compile fold p) p.slots greedy).run lo hi

theorem compiled (fold : Bool) (p : Pattern) : Forward (compile fold p) := by
  induction p with
  | empty => exact empty_forward
  | position last => exact anchor_forward last
  | one c => exact character_forward _
  | seq p q left right => exact left.sequence right
  | alt p q left right => exact left.either right
  | group i p sub => exact sub.capture i
  | times lo hi greedy p sub =>
    exact Repeat.forward (r:=⟨compile fold p,p.slots,greedy⟩) sub lo hi

theorem left_first (hit : compile fold p x k = some z) (q : Pattern) :
    compile fold (.alt p q) x k = some z := by rw [compile,either,hit];rfl

theorem backtrack (miss : compile fold p x k = none) (q : Pattern) :
    compile fold (.alt p q) x k = compile fold q x k := by rw [compile,either,miss];rfl

theorem matched (hit : compile fold p x some = some z) : Before x z := by
  obtain ⟨y,before,eq⟩ := (compiled fold p).success x some z hit
  cases eq
  exact before

theorem repetition (fold : Bool) (p : Pattern) (lo : Nat) (hi : Option Nat) (greedy : Bool)
    (x : Cursor) (k : Continue) :
    let r := Repeat.mk (compile fold p) p.slots greedy
    compile fold (.times lo hi greedy p) x k = r.frame r.run lo hi x k :=
  Repeat.equation (r:=⟨compile fold p,p.slots,greedy⟩) (compiled fold p) lo hi x k

end JsProof.Objects.RegExpCore
