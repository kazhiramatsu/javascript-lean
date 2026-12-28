import Test262TemporalTypesParse

/-!
A proof for each effective Script, from complete source bytes through
the final array exhaustion and the constructor checks of all exceptions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalTypes
