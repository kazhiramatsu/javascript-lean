import Test262RegExpSequenceExec
import Test262RegExpSequenceCompare

/-! Actual execution is independent of expected array contents.
The prepared string state and the match's own result array both
flow into the final observation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open StringScripts (World)
open TopLevel (Env)

structure Program where
  declarations : List Command
  names : Names
  site : Query
  target : Target
  deriving Lean.ToExpr

def perform (cs : List Command) (names : Names) (q : Query) :
    Option (Env × ObjectId × World) := do
  let e ← setup names cs
  let (i,h) ← call e q
  return (e,i,h)

def execute (p : Program) : Option World := do
  let (e,i,h) ← perform p.declarations p.names p.site
  confirm p.names e i h p.target

def Verified (p : Program) :=
  ∃ e i h t, Initialized p.names p.declarations e ∧ Called e p.site i h ∧
    Checked p.names e i h p.target t

theorem stages (before : perform p.declarations p.names p.site = some (e,i,h))
    (after : confirm p.names e i h p.target = some t) : Verified p := by
  obtain ⟨entry,assigned,more⟩ := Assign.bind_some_iff.mp before
  obtain ⟨⟨a,w⟩,ran,last⟩ := Assign.bind_some_iff.mp more
  cases last
  exact ⟨e,i,h,t,initialized assigned,called ran,checked after⟩

def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases hit : execute p with
  | none => rw [check,hit] at ok;cases ok
  | some t =>
    obtain ⟨⟨e,i,h⟩,before,after⟩ := Assign.bind_some_iff.mp hit
    exact stages before after

end JsProof.Test262.RegExpSequence
