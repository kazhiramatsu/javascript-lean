import Test262StringRawTagRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.StringRawTag

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

theorem Pass.source {strict src} (ok : Pass strict src) :
    ∃ header body ts p, src = script strict (header ++ body) ∧ headerOK header = true ∧
      TemplateValues.Scanner.Scanned [] false (bytes body) ts ∧ Parsed ts p ∧ Verified p := by
  obtain ⟨ts,p,⟨header,body,text,clean,tokens⟩,read,observed⟩ := ok
  exact ⟨_,_,_,_,text,clean,TemplateValues.scanned tokens,parsed read,observed⟩

end JsProof.Test262.StringRawTag
