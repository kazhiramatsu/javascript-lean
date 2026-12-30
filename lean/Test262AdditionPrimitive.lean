import Test262AdditionPrimitivePayload

/-!
Complete strict and non-strict Scripts, including every asserted result or exception, with all lexical payload and callback effects threaded through the derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AdditionPrimitive
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p h, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs (initial p.family) p.actions h

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  obtain ⟨h,checked⟩ := approved_iff.mp ok
  exact ⟨ts,p,h,lexedWith lex bind comment tokens strict,parsed,checked⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,h,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr ⟨h,checked⟩⟩

end JsProof.Test262.AdditionPrimitive
