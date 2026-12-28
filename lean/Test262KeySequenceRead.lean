import Test262KeySequenceLoop

set_option backward.match.sparseCases false
namespace JsProof.Test262.KeySequence
open JsProof.Test262.Runtime (Tokens)

def parse (ts : Tokens) : Option Program := do
  guard (BoundInvocation.safeReturn ts)
  let (defs,more) ← KeyIteration.setup 64 (ts.map Runtime.Token.lexeme)
  let (r,rest) ← KeyIteration.request more
  let (goal,names) ← instructions r rest
  guard (BoundInvocation.distinct (r.result::(KeyIteration.boundNames defs ++ names)))
  return ⟨defs,r.source,r.method,goal⟩

theorem closed {ts : Tokens} {p : Program} (yes : parse ts = some p) :
    BoundInvocation.safeReturn ts = true ∧ ∃ r rest names,
      instructions r rest = some (p.goal,names) ∧
      BoundInvocation.distinct (r.result::(KeyIteration.boundNames p.setup ++ names)) = true := by
  unfold parse at yes
  obtain ⟨safe,more⟩ := DescriptorScripts.guard_then.mp yes
  obtain ⟨⟨_,_⟩,_,head⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,next⟩ := Objects.Assign.bind_some_iff.mp head
  obtain ⟨⟨_,_⟩,read,last⟩ := Objects.Assign.bind_some_iff.mp next
  obtain ⟨names,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨safe,_,_,_,read,names⟩

end JsProof.Test262.KeySequence
