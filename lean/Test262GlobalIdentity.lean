import Test262GlobalIdentityRead

/-!
Whole-file certificates and their mode-sensitive replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

def Pass (onlyStrict strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs onlyStrict strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved onlyStrict p = true) (strict : Bool)
    (enabled : onlyStrict = true → strict = true) :
    Pass onlyStrict strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(approved_iff enabled).mp ok⟩

theorem Pass.replay (ok : Pass onlyStrict strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      (onlyStrict = true → strict = true) ∧ approved onlyStrict p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run.enabled,(approved_iff run.enabled).mpr run⟩

theorem Pass.restore (ok : Pass onlyStrict strict source)
    (original : ∀ ts, LexedWith lex strict source ts → parse ts = some (.save which v)) (id : ObjectId) :
    ∃ t, Restored (setup which id) 0 (varKey which.name) (varKey which.copy) (.object id)
      (GlobalPrimitive.num v) t := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  cases Option.some.inj (read.symm.trans (original ts spell))
  exact run.execution.2 id

end JsProof.Test262.GlobalIdentity
