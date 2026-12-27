import Test262AsyncEvalParamsContract

/-!
The dynamic declaration error occurs in the nested eval. The complete outer Script must parse successfully. Its execution mode and completion channel are part of the theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def Pass (promise strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧
    parse promise ts = some p ∧ ∀ old, p.Succeeds old

theorem pass {header body source : String} {ts : Tokens} {p : Program}
    {required : Modes} {promise : Bool}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse promise ts = some p)
    (ok : check required p = true) (strict : Bool) (included : required.includes strict = true) :
    Pass promise strict (script strict source) := by
  obtain ⟨rfl,all⟩ := check_iff.mp ok
  have noStrict : strict = false := by cases strict <;> first | rfl | cases included
  exact ⟨noStrict,ts,p,lexedWith lexAll bind comment tokens strict,parsed,all⟩

theorem Pass.checked {promise strict : Bool} {effective : String}
    (ok : Pass promise strict effective) :
    strict = false ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧
      parse promise ts = some p ∧ check .sloppy p = true := by
  obtain ⟨ordinary,ts,p,lexed,parsed,all⟩ := ok
  exact ⟨ordinary,ts,p,lexed,parsed,check_iff.mpr ⟨rfl,all⟩⟩

theorem Pass.evidence {promise strict : Bool} {effective : String}
    (ok : Pass promise strict effective) :
    strict = false ∧ ∃ ts p decl, LexedWith lexAll strict effective ts ∧
      parse promise ts = some p ∧ p.client.promise = promise ∧
      p.target.generator = !promise ∧ Evidence p decl := by
  obtain ⟨ordinary,ts,p,lexed,parsed,all⟩ := ok
  obtain ⟨channel,kind⟩ := (fits_iff p promise).mp (recognized parsed)
  obtain ⟨decl,evidence⟩ := ((p.succeeds_iff none).mp (all none)).evidence
  exact ⟨ordinary,ts,p,decl,lexed,parsed,channel,kind,evidence⟩

end JsProof.Test262.AsyncEvalParams
