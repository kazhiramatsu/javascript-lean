import Test262RegExpReferencesBindings

/-! The observation language is closed over literals. One optional
binding pattern and its assertions form an indivisible row. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)


inductive Row where
  | equalArrays (a : Operand) (b : RegExpMeasured.Expr)
  | missing (e : RegExpMeasured.Expr)
  | field (e : RegExpMeasured.Expr) (q : RegExpGroupView.Query)
  | bind (e : RegExpMeasured.Expr) (fields : Fields)
  deriving Lean.ToExpr

def run : Row → Option World
  | .equalArrays a b => pair a b
  | .missing e => do
    let (.primitive .null,h) ← evaluate e initial | none
    return h
  | .field e q => do
    let (.object i,h) ← evaluate e initial | none
    RegExpGroupView.observe h i false q
  | .bind e fs => bindAndRead e fs

inductive Ran : Row → World → Prop where
  | equalArrays : Compared a b t → Ran (.equalArrays a b) t
  | missing : Evaluated e initial (.primitive .null) h → Ran (.missing e) h
  | field : Evaluated e initial (.object i) h → RegExpGroupView.Observed h i false q t →
      Ran (.field e q) t
  | bind : Bound e fs h → Ran (.bind e fs) h

theorem ran (ok : run r = some t) : Ran r t := by
  cases r with
  | equalArrays => exact .equalArrays (paired ok)
  | missing =>
    obtain ⟨⟨v,h⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object | symbol => cases rest
    | primitive d =>
      cases d <;> cases rest
      exact .missing (evaluated call)
  | field =>
    obtain ⟨⟨v,h⟩,call,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | object i => exact .field (evaluated call) (RegExpGroupView.observed rest)
    | primitive | symbol => cases rest
  | bind => exact .bind (bound ok)

abbrev Program := List Row

def every (rs : Program) := rs.all (fun r => (run r).isSome)

def check (p : Program) := !p.isEmpty && every p

inductive All : Program → Prop where
  | empty : All []
  | step : Ran r t → All rs → All (r::rs)

def Verified (p : Program) := p ≠ [] ∧ All p

theorem executed (ok : every xs = true) : All xs := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨yes,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases hit : run x with
    | none => change (run x).isSome = true at yes;rw [hit] at yes;cases yes
    | some v => exact .step (ran hit) (ih rest)

theorem add (left : All xs) (right : All ys) : All (xs ++ ys) := by
  induction left with
  | empty => exact right
  | step h _ ih => exact .step h ih

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨more,steps⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(fun empty => by cases empty;cases more),executed steps⟩

end JsProof.Test262.RegExpReferences
