import Test262IntlTagAliasRead
import Test262IntlTagAliasRun

/-!
Source, text and mode binding. The profile fixes the permitted extension
class, including the separate evidence for yes-to-true and multi-use data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagAlias
open Values Objects


def Pass (profile : Profile) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed profile p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {profile : Profile}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify profile p = true) (mode : Bool) : Pass profile mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlTagAlias
