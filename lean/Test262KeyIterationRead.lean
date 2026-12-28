import Test262KeyIterationLoop

/-! All declarations across both loops share the Script environment.
A temporary snapshot and an extraction must refer to the same source. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.KeyIteration
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input)

def conclusion (found : Option String) (ts : Input) : Option (Request × Goal × List String) := do
  if let some (cp,more) := tempArray ts then
    guard found.isNone
    let (r,tail) ← request more
    let (g,extra) ← copied r cp tail
    return (r,g,extra)
  let (r,tail) ← request ts
  let (g,extra) ← body r found tail
  return (r,g,extra)

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  let (name,rest) ← foundName (ts.map Runtime.Token.lexeme)
  let (steps,xs) ← setup 64 rest
  let (r,g,extra) ← conclusion name xs
  guard (BoundInvocation.distinct (r.result :: (boundNames steps ++ extra)))
  return ⟨steps,r.source,r.method,g⟩

theorem distinct_names {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ ∃ result extra,
      BoundInvocation.distinct (result :: (boundNames p.setup ++ extra)) = true := by
  unfold parse at ok
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,head⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,next⟩ := Objects.Assign.bind_some_iff.mp head
  obtain ⟨⟨_,_,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨names,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨safe,_,_,names⟩

def lexAll := FunctionGate.lexAll

end JsProof.Test262.KeyIteration
