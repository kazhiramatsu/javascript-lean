import Test262ArgumentsRules

/-! A source certificate includes a complete parse and a derivation for
each required mode. Its argument map remains empty in strict mode.
Surviving sloppy-mode links are a subset of the initial ones. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArgumentScripts
open DescriptorScripts

def Completes (strict helper : Bool) (p : Program) : Prop :=
  admissible p = true ∧ ∃ final, Executed strict helper p final

theorem accepts_iff {strict helper : Bool} {p : Program} :
    accepts strict helper p = true ↔ ∃ final, Executed strict helper p final := by
  unfold accepts
  constructor
  · intro ok
    cases eq : invoke strict helper p with
    | none => rw [eq] at ok; cases ok
    | some final => exact ⟨_,invoke_iff.mp eq⟩
  · rintro ⟨final,steps⟩
    rw [invoke_iff.mpr steps]
    rfl

theorem check_iff {m : Modes} {helper : Bool} {p : Program} :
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
    parseProgram ts = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      (check_iff (p := actual) (m := m) (helper := helper)).mp evaluated strict required⟩

theorem Pass.effects {helper strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts p first last, LexedWith SearchScripts.lexAll strict effective ts ∧
      parseProgram ts = some p ∧ admissible p = true ∧ Entered strict p first ∧
      Steps strict helper first p.body last ∧ last.id = first.id ∧
      (strict = true → last.links = []) ∧ (∀ l, l ∉ first.links → l ∉ last.links) := by
  obtain ⟨ts,p,raw,parsed,safe,last,first,start,steps⟩ := ok
  refine ⟨ts,p,first,last,raw,parsed,safe,start,steps,steps.identity,?_,
    fun _ absent => steps.no_relink absent⟩
  intro eq
  cases eq
  exact Executed.no_strict_aliases (p := p) (helper := helper) ⟨first,start,steps⟩

end JsProof.Test262.ArgumentScripts
