import Test262RegExpSetAliasTerms

/-! Bracketed sequences are unions. A leading caret complements
the union once. A raw slash within a class needs no escape.
Outside brackets only one property escape is supported. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetAlias
open Values (Text)
open Objects.RegExpProperty (Term Rule)

def sequence (unicode : Bool) : Nat → Text → Option (List Term)
  | _,[93] => some []
  | n+1,s => do
    let (a,t) ← element unicode s
    return a :: (← sequence unicode n t)
  | 0,_ => none

def body (unicode : Bool) : Text → Option (List Term × Bool)
  | 91 :: 94 :: s => do return (← sequence unicode s.length s,true)
  | 91 :: s => do return (← sequence unicode s.length s,false)
  | s => do
    guard unicode
    let (a,[]) ← property s | none
    return ([a],false)

def mode : Text → Option Bool
  | [] => some false
  | [117] => some true
  | _ => none

def compile (s f : Text) : Option Rule := do
  let u ← mode f
  let (ts,inv) ← body u s
  return ⟨ts,inv,u⟩

theorem decoded (ok : compile s f = some p) :
    f = (if p.unicode then [117] else []) ∧
    body p.unicode s = some (p.body,p.inverse) := by
  unfold compile at ok
  obtain ⟨u,flag,more⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨⟨terms,inv⟩,parsed,done⟩ := Objects.Assign.bind_some_iff.mp more
  cases done
  refine ⟨?_,parsed⟩
  unfold mode at flag
  split at flag <;> cases flag <;> rfl

theorem slash (u : Bool) : body u [91,47,47,93] = some ([.point 47,.point 47],false) := rfl

end JsProof.Test262.RegExpSetAlias
