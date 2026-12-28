import Test262AsyncOptionalAwaitPullRules

/-!
Only the result carrying the expected cursor can resume the loop.
The report preserves the rejection reason and uses zero arguments on
success. Acceptance entails the precise sum and number of FIFO jobs.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.OptionalAwait
open Async (Outcome unitResult)

inductive Reaction (p : Program) (id : Nat) (s : Data) : Async.Job Tag → Data → Ops → Prop
  | resume {r t ops} : Resume p id s r t ops →
      Reaction p id s (.resume r, token s.cursor) t ops
  | success {v} : Reaction p id s (.report,.fulfilled v)
      {s with reports := s.reports ++ [[]]} [.settle 2 unitResult]
  | failure {e} : Reaction p id s (.report,.rejected e)
      {s with reports := s.reports ++ [[e]]} [.settle 2 unitResult]

theorem reaction_iff {p id s j t ops} : react p id s j = some (t,ops) ↔ Reaction p id s j t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := j
    cases tag with
    | report =>
      cases r <;> cases h
      · exact .success
      · exact .failure
    | resume =>
      rw [react] at h
      obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
      rw [AsyncEdge.guard_true ok]
      exact .resume (resume_iff.mp h)
  · intro h
    cases h with
    | resume step =>
      rw [react,AsyncEdge.allowed rfl]
      exact resume_iff.mpr step
    | _ => rfl

def rules (p : Program) : PromiseSpec.Client Tag Data where
  start := Initial p
  react := Reaction p
  accept s := s.reports = [[]]

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) := by
  refine ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,?_⟩
  intro s
  exact decide_eq_true_iff

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ p.expected = partialSum p.limit ∧ jobs.length = p.limit + 2

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted,_⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    obtain ⟨_,_,e⟩ := ok.execution (implements p)
    exact ⟨ts,p,jobs,lex,parsed,ok,(exact_answer p).mp h,(observations e).1⟩

end JsProof.Test262.OptionalAwait
