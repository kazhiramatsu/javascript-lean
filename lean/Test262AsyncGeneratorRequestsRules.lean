import Test262AsyncGeneratorRequestsStartRules

/-!
The same source derivation determines the three iterator replies,
the complete job history and the exact number of jobs that must run.
The history is checked independently of the order of request ids.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorRequests
open Async (Outcome unitResult)

inductive Initial (p : Program) : State → Ops → Prop
  | start {a ops} : Enter p a ops → Initial p ⟨a,[]⟩ ops

theorem initial_iff {p s ops} : launch p = (s,ops) ↔ Initial p s ops := by
  constructor
  · intro h
    have e : Initial p (launch p).1 (launch p).2 := .start (enter_rule p)
    rw [h] at e
    exact e
  · rintro ⟨e⟩
    rw [launch,enter_iff.mpr e]

theorem empty_iff {α : Type} {xs : List α} : xs.isEmpty = true ↔ xs = [] :=
  ⟨empty_of_isEmpty,by rintro rfl; rfl⟩

theorem idle_iff {b : Bool} : (!b) = true ↔ b = false := by cases b <;> decide

def rules (p : Program) : PromiseSpec.Client Tag State where
  start := Initial p
  react := Reaction
  accept s := Good s.actor.log.witnesses ∧ s.actor.log.reports = [Async.undef] ∧
    s.actor.log.waiting = [] ∧ s.actor.stream.buffer.pending = [] ∧
    s.actor.stream.executing = false ∧ s.actor.stream.code = [] ∧ List.Perm s.history p.sites

theorem implements (p : Program) : PromiseSpec.Implements p.driver (rules p) := by
  refine ⟨?_,fun _ _ _ _ _ => reaction_iff,?_⟩
  · intro s ops
    change some (launch p) = some (s,ops) ↔ Initial p s ops
    rw [Option.some.injEq,initial_iff]
  · intro s
    change p.accept s = true ↔ _
    simp only [Program.accept,Bool.and_eq_true,good_iff,decide_eq_true_iff,empty_iff,
      idle_iff,covered,PromiseSites.covered_iff,and_assoc]
    rfl

theorem delivered {p jobs} (h : PromiseSpec.Conforms (rules p) jobs) :
    (∃ s, Completed p jobs s) ∧ (jobs.map site).Nodup ∧ jobs.length = p.sites.length := by
  obtain ⟨_,_,e⟩ := h.execution (implements p)
  have done := completed e
  exact ⟨⟨_,done⟩,done.once,done.cost⟩

def Interpreted (helper strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse helper ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ (∃ s, Completed p jobs s) ∧
    (jobs.map site).Nodup ∧ jobs.length = p.sites.length

theorem interpreted_iff {helper strict source} :
    Interpreted helper strict source ↔ Pass helper strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted,_⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨ts,p,jobs,lex,parsed,ok,delivered ok⟩

end JsProof.Test262.AsyncGeneratorRequests
