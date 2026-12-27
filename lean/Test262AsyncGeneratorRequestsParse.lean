import Test262AsyncGeneratorRequestsAwait
import Test262AsyncGeneratorRequestsReentry

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
def parse (asyncHelpers : Bool) (ts : Tokens) : Option Program := do
  let choice := if asyncHelpers then Read.waiting ts else Read.joined ts <|> Read.nested ts
  let p ← choice
  guard (p.helper = asyncHelpers)
  return p

theorem parsed {helper : Bool} {ts : Tokens} {p : Program}
    (h : parse helper ts = some p) : p.helper = helper := by
  unfold parse at h
  obtain ⟨_,_,h⟩ := AsyncEdge.bind_some h
  obtain ⟨_,test,h⟩ := AsyncEdge.bind_some h
  cases h
  exact AsyncEdge.guard_true test

end JsProof.Test262.AsyncGeneratorRequests
