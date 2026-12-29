import Test262Uint8BrandRead

/-!
Bind the pass to the original body and exact sequence of harness calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Brand
open JsProof.Values JsProof.Objects JsProof.Objects.TypedArrays
open TypedArrayFamily TypedArraySetup TypedArrayStates TypedArrayInstances
open Uint8Guard (Hook Method State prepare optionArg fresh wrong_brand brand)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.effects (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ ts.map Runtime.Token.lexeme = Read.terms p ∧
    Runs p := by
  obtain ⟨ts,p,spelling,hit,checked⟩ := ok
  exact ⟨ts,p,spelling,parsed hit,checked⟩

end JsProof.Test262.Uint8Brand
