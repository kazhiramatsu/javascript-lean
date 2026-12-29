import Test262UriSurrogatesRead

/-!
Complete source-to-run correspondence for nested URIError tests, with one continuation per caught abrupt completion and exact allocation counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriSurrogates
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriReject (Ready Repeated)
open ErrorFamily (World)
open Arrays (maxLength slot)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Covers p ∧
    ∀ h, Ready h → ∃ t out, Ready t ∧ Executes p h t out ∧
      out.value = .undef ∧ out.errors = 0 ∧ out.index = p.hi+1 ∧ out.count = p.rows ∧
      out.previous = none ∧ out.first = 0 ∧
      t.heap.nodes.length = h.heap.nodes.length + out.count*p.shape.width

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have good := approved_iff.mp ok
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,good,?_⟩
  intro h ready
  obtain ⟨t,stable,run⟩ := good.traversed ready
  have exec : Executes p h t (finish p) := ⟨ready,run,rfl⟩
  exact ⟨t,_,stable,exec,postcondition exec⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,good,_⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr good⟩

end JsProof.Test262.UriSurrogates
