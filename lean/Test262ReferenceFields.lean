import Test262ReferenceFieldsRead

/-!
A completed source check exposes every statement, the last completion value and the final ordinary heap. Replay returns the selected run in its original strictness mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceFields
open Values (Text)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open WithEval (globalScope)
open ReferenceDelete (context global start put read cell own state ordinary constant)
open AnnexProperty (allowed permit)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p v t, LexedWith lex strict src ts ∧
    Read.commands 16 ts = some p ∧ p.any Read.observed = true ∧ Ran strict p v t

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check p = true) (strict) : Pass strict (script strict raw) := by
  obtain ⟨read,nonempty⟩ := parse_iff.mp parsed
  obtain ⟨v,t,proof⟩ := check_iff.mp ran strict
  exact ⟨ts,p,v,t,lexedWith lex bind comment tokens strict,read,nonempty,proof⟩

theorem replay (ok : Pass strict src) :
    ∃ ts p v t, LexedWith lex strict src ts ∧ parse ts = some p ∧ run strict p = some (v,t) := by
  obtain ⟨ts,p,v,t,seen,read,nonempty,ok⟩ := ok
  exact ⟨ts,p,v,t,seen,parse_iff.mpr ⟨read,nonempty⟩,run_iff.mpr ok⟩

end JsProof.Test262.ReferenceFields
