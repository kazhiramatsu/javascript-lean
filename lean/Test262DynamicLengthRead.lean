import Test262DynamicLengthProbe

set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicLength
open JsProof.Test262.Runtime (Tokens)

def action (fn : String) (ts : BoundInvocation.Input) : Option Action := do
  if let some rest := owns fn "prototype" ts then return ← lockedQuery fn rest
  let rest ← owns fn "length" ts
  readLength fn rest <|> removed fn rest <|> enumerate fn rest <|> writableQuery fn rest

def parse (ts : Tokens) : Option Program := do
  guard (DynamicFunction.gaps ts)
  let ((fn,b),rest) ← DynamicFunction.build (ts.map Runtime.Token.lexeme)
  guard (BoundInvocation.identifier fn)
  return ⟨b,← action fn rest⟩

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    ∃ fn rest, DynamicFunction.gaps ts = true ∧ BoundInvocation.identifier fn = true ∧
      DynamicFunction.build (ts.map Runtime.Token.lexeme) = some ((fn,p.builder),rest) ∧
      action fn rest = some p.action := by
  unfold parse at ok
  obtain ⟨valid,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨⟨⟨_,_⟩,_⟩,head,rest⟩ := Objects.Assign.bind_some_iff.mp more
  obtain ⟨name,tail⟩ := DescriptorScripts.guard_then.mp rest
  obtain ⟨_,found,eq⟩ := Objects.Assign.bind_some_iff.mp tail
  cases eq
  exact ⟨_,_,valid,name,head,found⟩

end JsProof.Test262.DynamicLength
