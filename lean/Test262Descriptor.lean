import Test262DescriptorSteps

/-! Source-level judgment for scripts observing ordinary property
descriptors, arrays and built-in wrapper fields. Acceptance is equivalent
to the existence of a statement derivation in each required mode. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DescriptorScripts
open Objects Values

def Completes (strict helper : Bool) (p : List Statement) : Prop :=
  p.any observes = true ∧ ∃ final, Sequence strict helper (initial p) p final

theorem accepts_iff {strict helper : Bool} {p : List Statement} :
    accepts strict helper p = true ↔ ∃ final, Sequence strict helper (initial p) p final := by
  unfold accepts
  constructor
  · intro ok
    cases eq : run strict helper (initial p) p with
    | none => rw [eq] at ok; cases ok
    | some final => exact ⟨_,run_iff.mp eq⟩
  · rintro ⟨final,steps⟩
    rw [run_iff.mpr steps]
    rfl

theorem check_iff {m : Modes} {helper : Bool} {p : List Statement} :
    check m helper p = true ↔
      ∀ strict, m.includes strict = true → Completes strict helper p := by
  simp only [check,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨observed,sloppy⟩,strict⟩ mode required
    refine ⟨observed,accepts_iff.mp ?_⟩
    cases mode
    · rw [required] at sloppy
      exact sloppy
    · rw [required] at strict
      exact strict
  · intro ok
    have holds : ∀ strict, (!m.includes strict || accepts strict helper p) = true := by
      intro strict
      cases test : m.includes strict with
      | true => exact accepts_iff.mpr (ok strict test).2
      | false => rfl
    refine ⟨⟨?_,holds false⟩,holds true⟩
    cases m with
    | strict => exact (ok true rfl).1
    | _ => exact (ok false rfl).1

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

end JsProof.Test262.DescriptorScripts
