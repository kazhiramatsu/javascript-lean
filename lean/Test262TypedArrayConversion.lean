import Test262TypedArrayConversionRead
import Test262TypedArrayConversionRun

/-! Exact Script source and independently checked conversion helper. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConversion

def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p t, ByteConversions.Parsed helper t ∧
    LexedWith (TypedArrayConversionScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p t

theorem pass_cut {helper src header body a b : String} {ts : Lex.Tokens} {program : Program}
    (harness : ∃ t, ByteConversions.Parsed helper t ∧ ByteConversions.Valid t)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayConversionScan.lexCut a b body = .ok ts)
    (parsed : parse ts = some program) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) := by
  obtain ⟨t,source,valid⟩ := harness
  exact ⟨a,b,ts,program,t,source,lexedWith _ bind comment tokens strict,parsed,
    (verified_iff valid).mp ok⟩

end JsProof.Test262.TypedArrayConversion
