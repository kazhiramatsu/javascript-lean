import Test262ForwardArgumentsRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.checks.isEmpty = false ∧ ∃ b, Created p.producer p.site.source b ∧
      validNames p b = true ∧ Completed strict b p

theorem pass {src header body : String} {ts : Scanned} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨seen,b,made,ok,done⟩ := verified accepted
  exact ⟨_,_,lexedWith lexAll joined comment lex strict,parsed,seen,b,made,ok,done strict⟩

end JsProof.Test262.ForwardArguments
