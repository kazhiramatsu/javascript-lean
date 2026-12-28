import Test262RegExpSequenceCommand
import Test262RegExpArrayExpected

/-! The expected literal's elements and input property are evaluated
from the completed string bindings. Expected array allocation, index
and input writes, and all comparisons use the actual result heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Text Datum Number)
open TopLevel (Env)
open RegExpArray (Expected)

structure Target where
  entries : List Expr
  index : Nat
  subject : Expr
  deriving Lean.ToExpr

def elements (e : Env) : List Expr → Option (List Datum)
  | [] => some []
  | a :: xs => do
    let s ← a.eval e
    return .text s :: (← elements e xs)

inductive Evaluated (e : Env) : List Expr → List Datum → Prop where
  | nil : Evaluated e [] []
  | cons : ReadExpr e a s → Evaluated e xs ys → Evaluated e (a :: xs) (.text s :: ys)

theorem evaluated (ok : elements e xs = some ys) : Evaluated e xs ys := by
  induction xs generalizing ys with
  | nil => cases ok;exact .nil
  | cons a xs ih =>
    rw [elements] at ok
    obtain ⟨v,expr,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨vs,tail,last⟩ := Assign.bind_some_iff.mp more
    cases last
    exact .cons (read_expr expr) (ih tail)

def expected (e : Env) (t : Target) : Option Expected := do
  let ds ← elements e t.entries
  let s ← t.subject.eval e
  return ⟨ds,.number (.ofNat t.index),s,none⟩

def Chosen (e : Env) (t : Target) (y : Expected) :=
  Evaluated e t.entries y.entries ∧ ReadExpr e t.subject y.input ∧
    y.index = .number (.ofNat t.index) ∧ y.brand = none

theorem chosen (ok : expected e t = some y) : Chosen e t y := by
  obtain ⟨ds,items,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,expr,last⟩ := Assign.bind_some_iff.mp more
  cases last
  exact ⟨evaluated items,read_expr expr,rfl,rfl⟩

end JsProof.Test262.RegExpSequence
