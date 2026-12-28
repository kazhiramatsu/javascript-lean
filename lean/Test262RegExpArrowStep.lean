import Test262RegExpArrowBody

/-! Each call starts by selecting an arm from the captured counter.
An else arm containing assertUnreachable has no successful derivation.
Arrow functions do not create their own arguments binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArrow
open Objects
open StringScripts (World)
open RegExpClosures (localVar)

abbrev Arms := List (Nat × Statements)

def select (n : Nat) : Arms → Option Statements
  | [] => none
  | (m,body) :: rest => if n = m then some body else select n rest

inductive Selected (n : Nat) : Arms → Statements → Prop where
  | first : Selected n ((n,body) :: rest) body
  | later : n ≠ m → Selected n rest target → Selected n ((m,body) :: rest) target

theorem selected (ok : select n xs = some stmts) : Selected n xs stmts := by
  induction xs with
  | nil => cases ok
  | cons item xs ih =>
    obtain ⟨m,body⟩ := item
    rw [select] at ok
    split at ok
    next same => cases ok;subst m;exact .first
    next ne => exact .later ne (ih ok)

inductive Plan where
  | fixed (body : Statements)
  | casesOf (arms : Arms)
  deriving Lean.ToExpr

def execute (name : String) (as : Args) (h : World) : Plan → Option World
  | .fixed body => run name as body h
  | .casesOf arms => do
    let n ← counter h name
    let stmts ← select n arms
    run name as (stmts ++ [.increase none]) h

inductive Executed (name : String) (as : Args) (h : World) : Plan → World → Prop where
  | fixed : Ran name as body h t → Executed name as h (.fixed body) t
  | casesOf : localVar h name = some (number n) → n ≤ ArraySearch.limit →
      Selected n arms body → Ran name as (body ++ [.increase none]) h t →
      Executed name as h (.casesOf arms) t

theorem executed (ok : execute name as h plan = some t) : Executed name as h plan t := by
  cases plan with
  | fixed => exact .fixed (ran ok)
  | casesOf =>
    rw [execute] at ok
    obtain ⟨n,seen,other⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨stmts,found,done⟩ := Assign.bind_some_iff.mp other
    exact .casesOf (counted seen).1 (counted seen).2 (selected found) (ran done)

structure Arrow where
  plan : Plan
  result : Expression
  deriving Lean.ToExpr

def action (name : String) (a : Arrow) : RegExpCallback.Action := fun h _ args => do
  let t ← execute name args h a.plan
  let (v,w) ← evaluate args t a.result
  return (.normal v,w)

def Applied (name : String) (a : Arrow) (h : World) (args : Args) (v : Objects.Value) (t : World) :=
  ∃ u, Executed name args h a.plan u ∧ Evaluated args u a.result v t

theorem applied (ok : action name a h self args = some out) :
    ∃ v t, out = (.normal v,t) ∧ Applied name a h args v t := by
  obtain ⟨u,performed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨v,t⟩,returned,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨v,t,rfl,u,executed performed,evaluated returned⟩

end JsProof.Test262.RegExpArrow
