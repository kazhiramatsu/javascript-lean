import Test262ErrorRenderRead

/-!
Each source has a complete lex and parse certificate, including the list of generic calls and the resulting heap growth.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorRender
open JsProof.Values JsProof.Objects
open Objects.ErrorText (nameKey messageKey defaultName join)
open Objects.Conversion (toStringKey)
open GlobalVisibility (ascii varKey)

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.calls (ok : Pass strict source)
    (generic : ∀ ts, LexedWith lex strict source ts → parse ts = some (.generic checks)) :
    ∃ t, Sequence initial checks t ∧ t.nodes.length = 5 + checks.length := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  cases Option.some.inj (read.symm.trans (generic ts spell))
  exact run.2.2

end JsProof.Test262.ErrorRender
