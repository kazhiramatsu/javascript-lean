import Test262UriHexRead

/-!
A closed script proof for all 65,514 non-hexadecimal UTF-16 units. It distinguishes a malformed first escape from an invalid continuation nibble.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHex
open JsProof.Values
open UriCodec (Mode escape Malformed)
open UriReject (Ready Reject Caught Repeated pad)

open ErrorFamily (World)
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    approved p = true ∧
    (∀ u, u < 65536 → NumericText.digit 16 u = none →
      Generated p.hole u ∧ Reject p.mode (p.hole.argument u)) ∧
    (∀ h : World, Ready h → ∃ t, Ready t ∧ Executes p h t ⟨4,65536,.undef,true⟩ ∧
      t.heap.nodes.length = h.heap.nodes.length + 65514)

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,ok,
    fun _ small bad => ⟨generated _ small,reject _ ok (selected_iff.mpr ⟨small,bad⟩)⟩,
    fun _ initial => all ok initial⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,good,_⟩ := ok
  exact ⟨ts,p,spell,read,good⟩

end JsProof.Test262.UriHex
