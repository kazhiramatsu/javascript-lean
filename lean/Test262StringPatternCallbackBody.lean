import Test262StringPatternArguments
import ObjectStringPlus

/-! Only a direct string addition of two indexed arguments is
supported. No this expression, mutable formal or escaping object can
observe a difference between mode-specific activation records. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringPatternCallback
open Objects
open Values (Text)
open StringScripts (World State operations)
open StringPatternReplace (text)

structure Body where
  left : Nat
  right : Nat
  deriving Lean.ToExpr

def operands (b : Body) (xs : List Objects.Value) : Option (Text × Text) := do
  let .primitive (.text x) ← slot xs b.left | none
  let .primitive (.text y) ← slot xs b.right | none
  return (x,y)

theorem picked (ok : operands b xs = some (x,y)) :
    slot xs b.left = some (text x) ∧ slot xs b.right = some (text y) := by
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,second,done⟩ := Assign.bind_some_iff.mp rest
    split at done
    next => cases done;exact ⟨first,second⟩
    next => cases done
  next => cases rest

theorem captures (s x y : Text) (m : RegExpReplace.Material)
    (two : m.captures = [some x,some y]) (plain : m.groups = .undef) :
    operands ⟨2,1⟩ (RegExpReplace.parameters s m) = some (y,x) := by
  rw [RegExpReplace.parameters]
  dsimp only
  rw [two,ite_eq_left plain]
  rfl

def applyBody (b : Body) (h : World) (self : Objects.Value) (xs : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  guard (decide (self = .undef))
  let (x,y) ← operands b xs
  let (s,t) ← Strings.Plus.add operations h x (text y)
  return (.normal (text s),t)

def Applied (b : Body) (h : World) (self : Objects.Value) (xs : List Objects.Value)
    (out : Outcome State Objects.Value) :=
  self = .undef ∧ ∃ x y s t,
    slot xs b.left = some (text x) ∧ slot xs b.right = some (text y) ∧
    Strings.Plus.Adds operations h x (text y) s t ∧ out = (.normal (text s),t)

theorem applied (ok : applyBody b h self xs = some out) : Applied b h self xs out := by
  obtain ⟨_,receiver,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,y⟩,pair,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨s,t⟩,sum,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨of_decide_eq_true (GeneratorMeta.guarded receiver),x,y,s,t,
    (picked pair).1,(picked pair).2,Strings.Plus.add_iff.mp sum,rfl⟩

end JsProof.Test262.StringPatternCallback
