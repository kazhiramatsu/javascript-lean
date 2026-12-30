import Test262HarnessRelativeRead

/-!
Both Scripts and the helper declaration are checked separately. Execution models UTC and the reset/catch outcome, with no commitment to the spelling of Date diagnostics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRelative
open Objects Objects.Dates
open Values (Text Number)
open GeneratorMeta (unpack guarded ascii V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def Pass (helper : String) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    DateRelative.Declared helper ∧ approved p = true ∧ Runs p

theorem verified {helper raw header body : String} {ts p}
    (declared : DateRelative.helper helper = true)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,DateRelative.declared declared,
    ok,executed ok⟩

end JsProof.Test262.HarnessRelative
