import Test262ReflectDataRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectData
open DescriptorScripts (Modes)

def obligation (p : List Command) := p.any called && p.any observation

def accepts (strict : Bool) (support : Support) (p : List Command) :=
  (run strict support (initial p) p).isSome

def checkWith (m : Modes) (support : Support) (p : List Command) :=
  obligation p && (!m.includes false || accepts false support p) &&
    (!m.includes true || accepts true support p)

def check (m : Modes) (helper : Bool) := checkWith m (if helper then .property else .base)

def Completes (strict : Bool) (support : Support) (p : List Command) : Prop :=
  obligation p = true ∧ ∃ final, Steps strict support (initial p) p final

theorem accepts_iff {strict : Bool} {support : Support} {p : List Command} :
    accepts strict support p = true ↔ ∃ final, Steps strict support (initial p) p final := by
  unfold accepts
  constructor
  · intro ok
    cases eq : run strict support (initial p) p with
    | none => rw [eq] at ok; cases ok
    | some final => exact ⟨_,run_iff.mp eq⟩
  · rintro ⟨final,steps⟩
    rw [run_iff.mpr steps]
    rfl

theorem check_iff {m : Modes} {support : Support} {p : List Command} :
    checkWith m support p = true ↔
      ∀ strict, m.includes strict = true → Completes strict support p := by
  simp only [checkWith,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨observed,sloppy⟩,strict⟩ mode required
    refine ⟨observed,accepts_iff.mp ?_⟩
    cases mode
    · rw [required] at sloppy
      exact sloppy
    · rw [required] at strict
      exact strict
  · intro ok
    have holds : ∀ strict, (!m.includes strict || accepts strict support p) = true := by
      intro strict
      cases test : m.includes strict with
      | true => exact accepts_iff.mpr (ok strict test).2
      | false => rfl
    refine ⟨⟨?_,holds false⟩,holds true⟩
    cases m with
    | strict => exact (ok true rfl).1
    | _ => exact (ok false rfl).1

def Pass (support : Support) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parse ts = some p ∧ Completes strict support p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Command}
    {m : Modes} {support : Support} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parse ts = some p)
    (evaluated : checkWith m support p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass support strict (script strict src) :=
  ⟨ts,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
    check_iff.mp evaluated strict required⟩

end JsProof.Test262.ReflectData
