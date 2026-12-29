import Test262AnnexHtmlRead

/-!
Connect every completed observation trace to the source bytes.
No host string encoder or JavaScript engine is used by this proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml
open Values (Text)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.assertions ≠ [] ∧ ∃ trace, Completed p.decl p.assertions trace

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,checked.mp ok⟩

theorem unique_execution {p : Program} (ok : check p = true) :
    ∃ t, Completed p.decl p.assertions t ∧ ∀ u, Completed p.decl p.assertions u → t = u := by
  obtain ⟨t,h⟩ := (checked.mp ok).2
  exact ⟨t,h,fun _ b => trace_unique h b⟩

end JsProof.Test262.AnnexHtml
