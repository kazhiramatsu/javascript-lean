import Test262SyncEvalParamsEffect
import Test262SyncEvalParamsParse

/-!
Complete source bytes checked through the shared header split. A missing declaration, malformed inner eval or mismatched mode cannot establish the execution claim.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧
    parse ts = some p ∧ p.Succeeds

theorem pass {header body source : String} {ts : Tokens} {p : Program}
    {required : Modes} (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check required p = true) (strict : Bool) (included : required.includes strict = true) :
    Pass strict (script strict source) := by
  obtain ⟨rfl,all⟩ := check_iff.mp ok
  have noStrict : strict = false := by cases strict <;> first | rfl | cases included
  exact ⟨noStrict,ts,p,lexedWith lexAll bind comment tokens strict,parsed,all⟩

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ strict = false ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse ts = some p ∧ check .sloppy p = true := by
  constructor
  · rintro ⟨ordinary,ts,p,lexed,read,ok⟩
    exact ⟨ordinary,ts,p,lexed,read,check_iff.mpr ⟨rfl,ok⟩⟩
  · rintro ⟨ordinary,ts,p,lexed,read,ok⟩
    exact ⟨ordinary,ts,p,lexed,read,(check_iff.mp ok).2⟩

theorem Pass.evidence {strict : Bool} {effective : String} (ok : Pass strict effective) :
    strict = false ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse ts = some p ∧ p.Evidence := by
  obtain ⟨ordinary,ts,p,lexed,read,success⟩ := ok
  exact ⟨ordinary,ts,p,lexed,read,Program.evidence success⟩

end JsProof.Test262.SyncEvalParams
