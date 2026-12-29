import Test262AggregateTargetRead

/-!
Verify source, construction, the actual prototype queries and the dynamic-code gate in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)
def Pass (dynamic strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed dynamic p

theorem verified {raw header body : String} {ts p dynamic}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass dynamic strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.AggregateTarget
