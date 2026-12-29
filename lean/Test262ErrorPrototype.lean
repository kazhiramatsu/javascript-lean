import Test262ErrorPrototypeRead

/-!
A deletion Script covers both strict and ordinary outcomes. The property helper's availability is checked separately from the Script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorPrototype
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData create)
open ErrorFamily (Family)

def Pass (helper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed helper p

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.strict_delete (ok : Pass true true source)
    (drop : ∀ ts, LexedWith lex true source ts → parse ts = some (.remove b)) :
    (Deletion.remove h ctor prototype).map (Deletion.enforce true) = some (.typeError,h) := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  cases Option.some.inj (read.symm.trans (drop ts spell))
  exact (run.2 true).2.2.1

end JsProof.Test262.ErrorPrototype
