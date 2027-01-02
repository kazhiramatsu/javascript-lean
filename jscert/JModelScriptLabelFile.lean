import JModelScriptLabel
import JModelPipeline

/-!
Tie the Script parse to the decoded label name, including its escaped
flag, and to statement execution. Preserve the profile-specific mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ScriptLabelFile
open Test262 Test262.LabelValue ScriptLabel
open AnnexEvalComposition (Trace)
open GeneratorMeta (num)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {f : Family}

theorem awaiting : LabelAwait.Pass strict src ↔
    Accepted sys s LabelAwait.lex LabelAwait.parse strict src (Evidence .awaiting) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,a,b,h⟩ => ⟨ts,p,a,b,observed_iff.mpr h⟩,
    fun ⟨ts,p,a,b,h⟩ => ⟨ts,p,a,b,observed_iff.mp h⟩⟩

theorem yielding : LabelYield.Pass strict src ↔
    strict = false ∧
    Accepted sys s LabelYield.lex LabelYield.parse strict src (Evidence .yielding) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ok,ts,p,a,b,h⟩ => ⟨ok,ts,p,a,b,observed_iff.mpr h⟩,
    fun ⟨ok,ts,p,a,b,h⟩ => ⟨ok,ts,p,a,b,observed_iff.mp h⟩⟩

theorem source (ok : supports f strict)
    (accepted : Accepted sys s LabelValue.lex (LabelValue.parse f.name) strict src
      (Evidence f)) :
    ∃ header body ts p c cs tail,
      src = script strict (header ++ body) ∧ headerOK header = true ∧
      Negative.Header.trim (bytes body) = c::cs ∧
      Negative.Names.readName c cs = some (⟨f.name,p.escaped⟩,tail) ∧
      Runtime.Lex.Scanned false false tail.rest ts.body ∧
      LabelValue.parse f.name ts = some p ∧ Allowed {strict} p ∧
      (Values.Number.ofNat p.value).finiteUnits = some (false,p.value * 2^1074) ∧
      ∀ {S : Type} (labels : List String) (u : S),
        Trace (mark p labels) u (.normal (some (num p.value))) u := by
  obtain ⟨ts,p,⟨header,body,bound,comment,tokens⟩,parsed,h⟩ := accepted_iff.mp accepted
  obtain ⟨c,cs,tail,start,name,remaining⟩ := scan_label tokens parsed
  exact ⟨header,body,ts,p,c,cs,tail,bound,comment,start,name,remaining,parsed,
    allowed h.1 strict ok,Values.Number.natural_exact h.2.1,h.2.2⟩

end JsProof.JSCert.Registered.ScriptLabelFile
