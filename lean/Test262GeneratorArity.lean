import Test262GeneratorArityRead

/-!
A complete run checks every statement. The helper bit is matched
against the whole observation sequence and the pinned harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorArity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩
end JsProof.Test262.GeneratorArity
