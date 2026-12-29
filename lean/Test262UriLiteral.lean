import Test262UriLiteralRead

/-!
A certificate pins the complete script and proves all calls, short-circuit paths and error allocations in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriLiteral
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open UriReject (Ready native)
open ErrorFamily (World Message)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p ≠ [] ∧
    ∀ h, Ready h → ∃ t, Ready t ∧ Runs h p t ∧
      t.heap.nodes.length = h.heap.nodes.length + count p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have good := approved_iff.mp ok
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,good.1,?_⟩
  intro h ready
  obtain ⟨t,stable,run⟩ := good.2 h ready
  exact ⟨t,stable,run,run.size⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,notEmpty,runs⟩ := ok
  refine ⟨ts,p,spell,read,approved_iff.mpr ⟨notEmpty,?_⟩⟩
  intro h ready
  obtain ⟨t,stable,run,_⟩ := runs h ready
  exact ⟨t,stable,run⟩

end JsProof.Test262.UriLiteral
