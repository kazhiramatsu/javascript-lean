import Test262TemporalFractionRead

/-!
Tie the parsed program back to the original bytes and exhibit an
execution even when no input world is supplied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

theorem execution {strict src} (h : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ∃ r, ∃ w : World Unit, Executed strict r p w := by
  obtain ⟨ts,p,lex,parsed,valid⟩ := h
  exact ⟨ts,p,lex,parsed,realized valid⟩

end JsProof.Test262.TemporalFraction
