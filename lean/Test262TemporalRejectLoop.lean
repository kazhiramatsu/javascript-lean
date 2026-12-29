import Test262TemporalRejectLoopRun

/-!
Bind the complete body, declarations and source-mode prefix to an
execution for every live intrinsic heap and either strictness mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRejectLoop
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Row Fixture Attempt Shared Live)
open GeneratorMeta (ascii key V)

def accepted (p : Program) := p.pairs && check p

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : accepted p = true) (strict : Bool) : Pass strict (script strict src) := by
  rw [accepted,Bool.and_eq_true] at ok
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok.1 ok.2 strict⟩

end JsProof.Test262.TemporalRejectLoop
