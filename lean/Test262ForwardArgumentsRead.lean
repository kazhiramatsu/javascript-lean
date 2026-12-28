import Test262ForwardArgumentsObserve
import Test262Source

set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments

def parse (s : Scanned) : Option Program := do
  guard (BoundInvocation.safeReturn s.1)
  let (g,ts) ← producer (s.1.map Runtime.Token.lexeme)
  let (obj,rest) ← emptyObject ts
  let ((context,call),tail) ← application rest
  let expectations ← assertions 32 tail
  let exclusions ← guards 16 s.2
  return ⟨g,obj,context,call,expectations ++ exclusions⟩

theorem complete {s : Scanned} {p : Program} (ok : parse s = some p) :
    BoundInvocation.safeReturn s.1 = true ∧
      ∃ xs ys tail, assertions 32 tail = some xs ∧ guards 16 s.2 = some ys ∧
        p.checks = xs ++ ys := by
  obtain ⟨safe,step⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨_,_⟩,_,first⟩ := Objects.Assign.bind_some_iff.mp step
  obtain ⟨⟨_,_⟩,_,second⟩ := Objects.Assign.bind_some_iff.mp first
  obtain ⟨⟨⟨_,_⟩,_⟩,_,third⟩ := Objects.Assign.bind_some_iff.mp second
  obtain ⟨xs,read,fourth⟩ := Objects.Assign.bind_some_iff.mp third
  obtain ⟨ys,guarded,last⟩ := Objects.Assign.bind_some_iff.mp fourth
  cases last
  exact ⟨safe,xs,ys,_,read,guarded,rfl⟩

end JsProof.Test262.ForwardArguments
