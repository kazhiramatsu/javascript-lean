import Test262RegExpSequenceBinding

/-! A compound += reads its left reference before the right operand,
computes string addition using the shared conversion rules and stores
back to that original reference. Even self-append reads the old cell. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Text)
open PrimitiveHome (key)
open RegExpSweep (Read Written text arithmetic)
open RegExpTemplate (initial)
open TopLevel (Env)

def append (e : Env) (name : String) (a : Expr) : Option Env := do
  let left ← getText e name
  let right ← a.eval e
  if Strings.allowed (left ++ right) then put e name (text (left ++ right)) else none

def Appended (e : Env) (name : String) (a : Expr) (u : Env) :=
  ∃ left right, Read e (key name) (text left) ∧ ReadExpr e a right ∧
    Compound.Calculated arithmetic .add initial (text left) (text right)
      (.normal (text (left ++ right)),initial) ∧
    Written e (key name) (text (left ++ right)) u

theorem appended (ok : append e name a = some t) : Appended e name a t := by
  obtain ⟨left,read,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨right,operand,last⟩ := Assign.bind_some_iff.mp more
  split at last
  next room =>
    exact ⟨left,right,read_text read,read_expr operand,
      RegExpSweep.Input.evaluated (t := .add left right) room initial,assigned last⟩
  next => cases last

theorem doubled (old : getText e name = some s) (ok : append e name (.name name) = some t) :
    Written e (key name) (text (s ++ s)) t := by
  unfold append at ok
  rw [Expr.eval,old] at ok
  dsimp only [Bind.bind,Option.bind] at ok
  split at ok
  · exact assigned ok
  · cases ok

end JsProof.Test262.RegExpSequence
