import Test262StackAccessRead

/-!
The same proof applies to both language modes. The throwing assignment stops inside the accessor, before the outer reference can use its strict flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackAccess
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorIdentity (Target seed place isError Branded)
open JsProof.Objects.Iteration
def Pass (mode : Mode) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode p

theorem verified {raw header body : String} {ts p mode}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass mode strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved mode p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

end JsProof.Test262.StackAccess
