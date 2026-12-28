import Test262RegExpCompileCoercionScope

/-! Error assertions are followed by further reads in the state
produced by the conversion. The source binding and a receiver freshly
created inside the callback are distinct objects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileCoercion
open Objects
open RegExpRecompile (Machine method)
open RegExpSetSite (Literal)

structure Probe where
  goal : Goal
  receiver : Option Literal
  pattern : Operand
  flags : Operand
  deriving Lean.ToExpr

def invoke (s : Setup) (k : Sites) (m : Machine) (x : Probe) : Option Machine := do
  if x.goal.expected.check m.heap then
    let (i,u) ← receiver s k m x.receiver
    if (method i).check u.heap then
      let p ← get s k u x.pattern
      let f ← get s k u x.flags
      call u i p f x.goal
    else none
  else none

def Invoked (s : Setup) (k : Sites) (m : Machine) (x : Probe) (t : Machine) :=
  x.goal.expected.Read m.heap ∧ ∃ i u p f,
    Receiver s k m x.receiver i u ∧ (method i).Read u.heap ∧
    Read s k u x.pattern p ∧ Read s k u x.flags f ∧ Called u i p f x.goal t

theorem invoked (ok : invoke s k m x = some t) : Invoked s k m x t := by
  unfold invoke at ok
  split at ok
  next check =>
    obtain ⟨⟨i,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next method =>
      obtain ⟨p,pat,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨f,flag,ran⟩ := Assign.bind_some_iff.mp rest
      exact ⟨RegExpMatch.Lookup.read check,i,u,p,f,received hit,RegExpMatch.Lookup.read method,
        read pat,read flag,called ran⟩
    next => cases rest
  next => cases ok

inductive Command where
  | fail (x : Probe)
  | run (a : RegExpRecompile.Action)
  deriving Lean.ToExpr

def step (s : Setup) (k : Sites) (m : Machine) : Command → Option Machine
  | .fail x => invoke s k m x
  | .run a => RegExpRecompile.step s.subject k.subject m (.action a)

inductive Step (s : Setup) (k : Sites) (m : Machine) : Command → Machine → Prop where
  | fail : Invoked s k m x t → Step s k m (.fail x) t
  | run : RegExpRecompile.Step s.subject k.subject m (.action a) t → Step s k m (.run a) t

theorem stepped (ok : step s k m c = some t) : Step s k m c t := by
  cases c with
  | fail => exact .fail (invoked ok)
  | run => exact .run (RegExpRecompile.stepped ok)

end JsProof.Test262.RegExpCompileCoercion
