import Test262FunctionNameEditsBody

/-! All invocations share one evolving heap. Helpers are fixed declarations, with strictness local to each function body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

def select (p : Program) (h : Invocation) := if h.strict then p.strict else p.sloppy

def calls (p : Program) : List Invocation → Store → Option Store
  | [],s => some s
  | x::xs,s => do
    let (i,u) ← evaluate s x.target
    let t ← run (select p x) x.strict u i
    calls p xs t

inductive Calls (p : Program) : List Invocation → Store → Store → Prop where
  | nil : Calls p [] s s
  | cons {x : Invocation} (target : Loaded s x.target i u)
      (step : Ran (select p x) x.strict u i t)
      (rest : Calls p xs t z) : Calls p (x::xs) s z

theorem called {p xs s t} (ok : calls p xs s = some t) : Calls p xs s t := by
  induction xs generalizing s with
  | nil => cases ok;exact .nil
  | cons x xs ih =>
    obtain ⟨⟨_,_⟩,load,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,step,r⟩ := Assign.bind_some_iff.mp r
    exact .cons (loaded load) (ran step) (ih r)

end JsProof.Test262.FunctionNameEdits
