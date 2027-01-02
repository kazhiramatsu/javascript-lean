import FlowClassStringReplaceApply

/-! All positions are chosen on the original text before the first
    call. Abrupt completion records the attempted prefix, each prior
    callback and conversion, and the failing step's exact heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallReplacement
open Objects
open Objects.Strings.Replacement (Mode)
open Values (Text)
open Linear (effect sequence machine effect_of_implements)
open ObjectEffect (next chain)
open TextReplacement (findAll indices)
variable {S : Type} {m : Coercion.Methods S Empty Empty} {ops : Strings.Ops S}

def calls (m : Coercion.Methods S Empty Empty) (ops : Strings.Ops S)
    (mode : Mode) (j : Strings.Functional.Job) : Program S :=
  .read fun h =>
    if m.callable h j.fn && Strings.allowed j.subject && Strings.allowed j.search then
      (findAll mode j.subject j.search).bind (walk m ops j [] 0)
    else .blocked "invalid functional replacement"

theorem calls_effect (ok : Coercion.Models machine m ops.conversion) (mode j h) :
    effect (calls m ops mode j) h = (Strings.Functional.run ops mode j h).map pair := by
  rw [calls,effect,ok.callable,Strings.Functional.run]
  cases ops.conversion.callable h j.fn && Strings.allowed j.subject && Strings.allowed j.search with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,sequence,indices]
    exact walk_effect ok ..

theorem calls_iff (ok : Coercion.Models machine m ops.conversion) {mode j h out t} :
    Runs machine (calls m ops mode j) h out t ↔
      Strings.Functional.Executed ops mode j h out ∧ out.heap = t := by
  rw [exact_run (calls_effect ok ..),Strings.Functional.run_iff]

theorem complete (ok : Coercion.Models machine m ops.conversion) {mode j h out t value}
    (ran : Runs machine (calls m ops mode j) h out t) (done : out.result = .normal value) :
    Strings.Replacement.Matches j.subject j.search mode 0 out.attempted ∧
    Strings.Functional.Prior ops j h out.attempted t ∧ Text.Representable value := by
  obtain ⟨all,rfl⟩ := (calls_iff ok).mp ran
  exact all.complete done

theorem failed (ok : Coercion.Models machine m ops.conversion) {mode j h out t}
    (ran : Runs machine (calls m ops mode j) h out t)
    (raised : Strings.Functional.Abrupt out.result) :
    ∃ before i after u, Strings.Replacement.Matches j.subject j.search mode 0
      (before ++ i :: after) ∧ out.attempted = before ++ [i] ∧
      Strings.Functional.Prior ops j h before u ∧
      Strings.Functional.Applied ops j u i (out.result,t) := by
  obtain ⟨all,rfl⟩ := (calls_iff ok).mp ran
  exact all.failed raised

theorem skip (ok : Coercion.Models machine m ops.conversion) {mode j h out t}
    (ran : Runs machine (calls m ops mode j) h out t)
    (absent : ∀ i, ¬ Strings.Occurrence.At j.subject j.search i) :
    out.result = .normal j.subject ∧ t = h ∧ out.attempted = [] := by
  obtain ⟨all,rfl⟩ := (calls_iff ok).mp ran
  exact all.skip absent

end JsProof.Flow.CallReplacement
