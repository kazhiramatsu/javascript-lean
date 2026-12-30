import Test262RegExpMatchDepthGroup

/-! A closed assertion cannot see allocations made by other closed
assertions. The sole local binding and all of its destructive checks
occupy one inseparable row. Other rows use only fresh literal operands. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)


inductive Position where
  | slot (n : Nat)
  | group (k : Text)
  deriving Lean.ToExpr

inductive Row where
  | nested (qs : Expected) (e : RegExpMeasured.Expr)
  | size (x : Operand) (n : Nat)
  | inline (a b : Nat) (e : RegExpMeasured.Expr) (k : Position)
  | group (name : String) (e : RegExpMeasured.Expr) (qs : List Query)
  deriving Lean.ToExpr

def target (e : RegExpMeasured.Expr) : Position → Target
  | .slot n => .row e n
  | .group k => .named e k

def accepted : Row → Bool
  | .nested qs e => deep qs e
  | .size x n => size x n
  | .inline a b e k => (pair initial a b (target e k)).isSome
  | .group name e qs => (block name e qs).isSome

inductive Accepted : Row → Prop where
  | nested : Deep qs e → Accepted (.nested qs e)
  | size : Sized x n → Accepted (.size x n)
  | inline : Pair initial a b (target e k) t → Accepted (.inline a b e k)
  | group : Block name e qs t → Accepted (.group name e qs)

theorem accepted_ok (ok : accepted r = true) : Accepted r := by
  cases r with
  | nested => exact .nested (deep_equal ok)
  | size => exact .size (sized ok)
  | inline a b e k =>
    cases eq : pair initial a b (target e k) with
    | none => rw [accepted,eq] at ok;cases ok
    | some => exact .inline (paired eq)
  | group name e qs =>
    cases eq : block name e qs with
    | none => rw [accepted,eq] at ok;cases ok
    | some => exact .group (block_ok eq)

abbrev Program := List Row

def every (rs : Program) := rs.all (fun r => accepted r)

def check (p : Program) := !p.isEmpty && every p

inductive All : Program → Prop where
  | empty : All []
  | step : Accepted r → All rs → All (r::rs)

def Verified (p : Program) := p ≠ [] ∧ All p

theorem executed (ok : every xs = true) : All xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (accepted_ok yes) (ih rest)

theorem add (left : All xs) (right : All ys) : All (xs ++ ys) := by
  induction left with
  | empty => exact right
  | step h _ ih => exact .step h ih

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨more,steps⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun empty => by cases empty;cases more),executed steps⟩


end JsProof.Test262.RegExpMatchDepth
