import Test262StringPatternFrame

/-! Compare the Number returned by one search with a literal or the
result of a separate search. Evaluate the right operand on the heap
left by the first one. Strict inequality guards the throw branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.StringPatternSearch
open Objects StringPattern
open StringScripts (World)
open Values (Number)

inductive Operand where
  | fixed (n : Number)
  | search (p : Pattern)
  deriving Lean.ToExpr

structure Row where
  actual : Pattern
  expected : Operand
  deriving Lean.ToExpr

structure Program where
  setup : Setup
  rows : List Row
  deriving Lean.ToExpr

def eval (f : Frame) (h : World) : Operand → Option (Number × World)
  | .fixed n => some (n,h)
  | .search p => do
    let (.primitive (.number n),t) ← call .search f h p | none
    return (n,t)

inductive Evaluated (f : Frame) (h : World) : Operand → Number → World → Prop where
  | fixed : Evaluated f h (.fixed n) n h
  | search : Called .search f h p (.primitive (.number n)) t → Evaluated f h (.search p) n t

theorem evaluated (ok : eval f h a = some (n,t)) : Evaluated f h a n t := by
  cases a with
  | fixed => cases ok;exact .fixed
  | search p =>
    rw [eval] at ok
    obtain ⟨⟨v,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | primitive d => cases d <;> cases rest;exact .search (called ran)
    | _ => cases rest

def run (f : Frame) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do
    let (x,t) ← eval f h (.search r.actual)
    let (y,u) ← eval f t r.expected
    guard (x.strictEqual y)
    run f u rs

inductive Runs (f : Frame) : World → List Row → World → Prop where
  | done : Runs f h [] h
  | step : Evaluated f h (.search r.actual) x t → Evaluated f t r.expected y u →
      x.strictEqual y = true → Runs f u rs v → Runs f h (r::rs) v

theorem runs (ok : run f h rows = some out) : Runs f h rows out := by
  induction rows generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨⟨_,_⟩,left,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,right,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
    exact .step (evaluated left) (evaluated right) (GeneratorMeta.guarded yes) (ih done)

def check (p : Program) : Bool := Id.run do
  if p.rows.isEmpty then return false
  let some (f,h) := prepare p.setup | return false
  return (run f h p.rows).isSome

def Verified (p : Program) :=
  p.rows ≠ [] ∧ ∃ f h out, Prepared p.setup f h ∧ Runs f h p.rows out

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases rows : p.rows with
  | nil => rw [rows] at ok;cases ok
  | cons r rs =>
    rw [rows] at ok
    unfold Verified
    rw [rows]
    refine ⟨List.cons_ne_nil _ _,?_⟩
    cases init : prepare p.setup with
    | none => rw [init] at ok;cases ok
    | some pair =>
      obtain ⟨f,h⟩ := pair
      rw [init] at ok
      change (run f h (r::rs)).isSome = true at ok
      cases saved : run f h (r::rs) with
      | none => rw [saved] at ok;cases ok
      | some out =>
        exact ⟨_,_,out,prepared init,runs saved⟩

end JsProof.Test262.StringPatternSearch
