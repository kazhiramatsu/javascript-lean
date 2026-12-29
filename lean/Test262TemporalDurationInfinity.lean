import Test262TemporalDurationInfinityRead

/-! Both strict and sloppy Scripts require the same full source and
two completed sweeps over the original fields. The realization theorem
also supplies a concrete admissible input heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationInfinity
open Objects Objects.Temporal
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)
open TemporalInfinity (Sign Supply Holds Fetch entry overflow)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

theorem execution {strict src} (h : Pass strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ∃ r sym, ∃ w t : World Unit, Initial r sym p w ∧ Executed strict r sym p w t := by
  obtain ⟨ts,p,lex,parsed,valid⟩ := h
  exact ⟨ts,p,lex,parsed,realized valid⟩

end JsProof.Test262.TemporalDurationInfinity
