import Test262HarnessCatchRead

/-!
Both Script modes with exact helper selection. A successful catch must preserve the write to the outer binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessCatch
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)
def Pass (helper : Helper) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs helper p

theorem verified {helper : Helper} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.HarnessCatch
