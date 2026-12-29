import Test262UriRejectRead

/-!
The accepted script forces catches for every generated argument. Constructor lookup, normal completion, final counters and allocation totals are part of the exported contract.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

open ErrorFamily (World)

def Pass (strict : Bool) (source : String) :=
  ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ Covers a ∧
    ∀ h : World, Ready h → ∃ t out, Ready t ∧ Executes a h t out ∧
      out.value = .undef ∧ out.errors = 0 ∧ out.index = a.hi+1 ∧ out.count = a.rows ∧
      out.previous = none ∧ t.heap.nodes.length = h.heap.nodes.length + out.count*a.shape.count

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have cover := approved_iff.mp ok
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,cover,?_⟩
  intro h state
  obtain ⟨t,next,run,_⟩ := success cover state
  exact ⟨t,finish p,next,run,postcondition run⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ approved a = true := by
  obtain ⟨ts,p,spell,read,good,_⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr good⟩

theorem Pass.all_inputs (ok : Pass strict source) :
    ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧
      ∀ i, a.lo ≤ i → i ≤ a.hi → ∀ j, a.shape.first ≤ j → j < a.shape.first+a.shape.count →
        Reject a.mode (a.shape.input i j) := by
  obtain ⟨ts,a,spell,read,cover,_⟩ := ok
  exact ⟨ts,a,spell,read,fun _ b c _ d e => cover.rejects b c d e⟩

end JsProof.Test262.UriReject
