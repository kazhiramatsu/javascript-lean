import JModelTemplateTagReceiver

/-!
Use the mode selected by the reader for every call. The plain and
arrow pair's expected receiver is independent of the actual mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTagFile
open Test262 Test262.TemplateTags
open AsyncMachine (Ends)

def job (strict : Bool) : TemplateTags.Program → IsolatedRead.Job Unit
  | .list p => TemplateTagApply.script p
  | .pair undef x y => TemplateTagReceiver.pair strict undef x y
  | .member s => TemplateTagReceiver.member strict s

theorem effects {p : TemplateTags.Program} {strict : Bool} :
    Ends (job strict p) () () () ↔ Effects strict p := by
  cases p with
  | list => exact TemplateTagApply.both
  | pair => exact TemplateTagReceiver.paired
  | member => rw [job,IsolatedRead.trace,TemplateTagReceiver.member_eq,Effects]

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {m : TemplateTags.Mode} {strict : Bool} {src : String} :
    TemplateTags.Pass m strict src ↔
      m.includes strict = true ∧
      Accepted sys s TemplateTags.lex (TemplateTags.read m) strict src
        (fun p => Ends (job strict p) () () ()) := by
  rw [accepted_iff]
  exact ⟨fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,effects.mpr d⟩,
    fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,effects.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateTagFile
