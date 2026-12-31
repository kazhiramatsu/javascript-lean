import Test262ArgumentIteratorFramesRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.ArgumentIteratorFrames

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, strict = false ∧ LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) : Pass false (script false src) :=
  ⟨ts,p,rfl,lexedWith lexAll joined comment lex false,parsed,verified accepted⟩

end JsProof.Test262.ArgumentIteratorFrames
