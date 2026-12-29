import Test262ProxyRemoveScript
import Test262ProxyRemoveCheck
import Test262Reflexivity

/-!
Certify a single required mode or both variants from the same parsed input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyRemove
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p

def both (p : Program) := verify false p && verify true p

theorem passOne {src header body : String} {ts : Tokens} {p : Program} {mode : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify mode p = true) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : both p = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [both,Bool.and_eq_true] at done
  cases mode
  · exact passOne bind comment lex read done.1
  · exact passOne bind comment lex read done.2

end JsProof.Test262.ProxyRemove
