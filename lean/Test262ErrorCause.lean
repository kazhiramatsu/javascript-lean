import Test262ErrorCauseRead

/-!
A verified source fixes the native helper gate, every descriptor flag and every successful construction, even after earlier property probes removed their targets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)
open ErrorIdentity (place Live Ready seed Target)
open ErrorRender (noGetters)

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


theorem Pass.native_iterations (pass : Pass true strict source) :
    ∃ ts p t, LexedWith lex strict source ts ∧ parse ts = some p ∧
      Sequence base p.jobs t ∧ p.jobs.length = if p.cause.isSome then 28 else 7 := by
  obtain ⟨ts,p,spell,read,native,_,_,t,seq,_⟩ := pass
  refine ⟨ts,p,t,spell,read,seq,?_⟩
  cases p with
  | mk g m c f => cases g <;> cases native <;> cases c <;> rfl

end JsProof.Test262.ErrorCause
