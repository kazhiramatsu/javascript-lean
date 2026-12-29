import Test262TemporalDurationOperandRead

/-!
A proof starts at the exact program text. It quantifies over any ambient
realm and also supplies a concrete execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperand
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Live Ready Op)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalDurationString (Make Stored Ambient Expect Observed Converted allocate make_duration agree observed)

def Pass (helper strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict helper p

theorem pass {helper src header body ts p}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

theorem execution {helper strict src} (h : Pass helper strict src) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      ∃ r, ∃ w t : World Unit, Ambient r p.call.site w ∧ Runs strict helper r p w t := by
  obtain ⟨ts,p,lex,syntaxOk,_,run⟩ := h
  obtain ⟨t,proof,_⟩ := run _ _ (TemporalDurationString.Example.ambient p.call.site)
  exact ⟨_,_,lex,syntaxOk,_,_,t,TemporalDurationString.Example.ambient p.call.site,proof⟩

end JsProof.Test262.TemporalDurationOperand
