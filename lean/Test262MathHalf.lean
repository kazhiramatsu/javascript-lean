import Test262MathHalfRead

/-!
A pass binds the Script and the separately parsed helper source to one checked table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathHalf
open JsProof.Values JsProof.Objects
open DataViews (SmallFloat)
open ByteConversions (Table Column Field Row atIndex)

def Pass (helper : String) (strict : Bool) (source : String) :=
  ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧
    ByteConversions.Parsed helper t ∧ Runs p t

theorem verified {helper raw header body : String} {ts p}
    (valid : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass helper strict (script strict raw) := by
  obtain ⟨t,table,checks⟩ := valid
  exact ⟨ts,p,t,lexedWith lex bind comment tokens strict,parsed,table,(approved_iff checks).mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧
      ByteConversions.Parsed helper t ∧ ByteConversions.Valid t ∧ approved p = true := by
  obtain ⟨ts,p,t,spell,read,table,run⟩ := ok
  exact ⟨ts,p,t,spell,read,table,run.valid,(approved_iff run.valid).mpr run⟩

end JsProof.Test262.MathHalf
