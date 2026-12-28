import Test262RegExpSequenceInput

/-! Hoist all var declarations, including the later comparison loop,
then run each initializer or compound assignment in source order. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open Values (Text)
open PrimitiveHome (key)
open RegExpSweep (Written text declare Declared declared)
open RegExpPatternReplace (start)
open TopLevel (Env)

inductive Command where
  | bind (name : String) (value : Expr)
  | update (name : String) (value : Expr)
  deriving Lean.ToExpr

def declarations : List Command → List Key
  | [] => []
  | .bind name _ :: cs => key name :: declarations cs
  | .update _ _ :: cs => declarations cs

def assignments (e : Env) : List Command → Option Env
  | [] => some e
  | .bind name a :: cs => do
    let v ← a.eval e
    let u ← put e name (text v)
    assignments u cs
  | .update name a :: cs => do
    let u ← append e name a
    assignments u cs

inductive Ran : Env → List Command → Env → Prop where
  | empty : Ran e [] e
  | bind : ReadExpr e a s → Written e (key x) (text s) t →
      Ran t cs u → Ran e (.bind x a :: cs) u
  | update : Appended e x a t → Ran t cs u → Ran e (.update x a :: cs) u

theorem ran (ok : assignments e cs = some t) : Ran e cs t := by
  induction cs generalizing e with
  | nil => cases ok;exact .empty
  | cons c cs ih =>
    cases c with
    | bind x a =>
      rw [assignments] at ok
      obtain ⟨s,read,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨u,write,last⟩ := Assign.bind_some_iff.mp more
      exact .bind (read_expr read) (assigned write) (ih last)
    | update x a =>
      rw [assignments] at ok
      obtain ⟨u,op,more⟩ := Assign.bind_some_iff.mp ok
      exact .update (appended op) (ih more)

abbrev Names := RegExpSweep.Names

def keys (x : Names) (cs : List Command) := declarations cs ++ [x.s,x.r,x.k]

def setup (x : Names) (cs : List Command) := do
  let u ← declare (keys x cs) start
  assignments u cs

def Initialized (x : Names) (cs : List Command) (e : Env) :=
  ∃ u, Declared (keys x cs) start u ∧ Ran u cs e

theorem initialized (ok : setup x cs = some e) : Initialized x cs e := by
  obtain ⟨u,cells,result⟩ := Assign.bind_some_iff.mp ok
  exact ⟨u,declared cells,ran result⟩

end JsProof.Test262.RegExpSequence
