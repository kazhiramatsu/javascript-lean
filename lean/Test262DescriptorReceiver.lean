import Test262DescriptorReceiverRead

/-! A verdict for each enabled Script mode, with propertyHelper
availability supplied by the harness. Each mode starts in a fresh
intrinsic realm with all user var declarations reserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorReceiver
open DescriptorScripts (Statement Modes)

def check (m : Modes) (helper : Bool) (p : List Statement) :=
  safe p && obligation p && (!m.includes false || accepts false helper p) &&
    (!m.includes true || accepts true helper p)

theorem check_iff {m : Modes} {helper : Bool} {p : List Statement} :
    check m helper p = true ↔
      ∀ strict, m.includes strict = true → Completes strict helper p := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨safe,observed⟩,sloppy⟩,strict⟩ mode required
    refine ⟨safe,observed,accepts_iff.mp ?_⟩
    cases mode
    · rw [required] at sloppy;exact sloppy
    · rw [required] at strict;exact strict
  · intro ok
    have holds : ∀ strict, (!m.includes strict || accepts strict helper p) = true := by
      intro strict
      cases test : m.includes strict with
      | true => exact accepts_iff.mpr (ok strict test).2.2
      | false => rfl
    have witness : ∃ strict, m.includes strict = true := by
      cases m with
      | strict => exact ⟨true,rfl⟩
      | _ => exact ⟨false,rfl⟩
    obtain ⟨flag,yes⟩ := witness
    exact ⟨⟨⟨(ok flag yes).1,(ok flag yes).2.1⟩,holds false⟩,holds true⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parse ts = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Statement}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
    check_iff.mp evaluated strict required⟩

end JsProof.Test262.DescriptorReceiver
