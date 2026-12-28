import Test262AsyncConstructDispatchRules

/-!
The queue history distinguishes construction errors from later
invocation effects. A normal completion entails the expected history,
one successful report and delivery of every issued request in order.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncConstruct
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

inductive Reaction (p : Program) (fresh : Nat) (s : Actor) (j : Job) : Actor → List Op → Prop
  | record {t ops} : Dispatch s p j t ops →
      Reaction p fresh s j {t with history := s.history ++ [j.1]} ops

theorem reaction_iff {p fresh s j t ops} :
    next p fresh s j = some (t,ops) ↔ Reaction p fresh s j t ops := by
  constructor
  · intro h
    unfold next at h
    obtain ⟨⟨_,_⟩,step,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .record (dispatch_iff.mp step)
  · rintro ⟨step⟩
    rw [next,dispatch_iff.mpr step]
    rfl

def rules (p : Program) : PromiseSpec.Client Task Actor where
  start := Initial p
  react := Reaction p
  accept s := view s = expected p

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) :=
  ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,fun _ => decide_eq_true_iff⟩

def Origin : Program → Prop
  | .early e => ∃ f, Restriction e f
  | .invoke c => ∃ code response, compile c.strings = some (.executable code) ∧
      firstStep code c.inputs = some response ∧
      ((response = .complete ∧ c.first = none) ∨
        ∃ v test, response = .produce v ∧ c.first = some test)

theorem origin {p s jobs t} (h : Execution p s jobs t) : Origin p := by
  cases p with
  | early e =>
    obtain ⟨_,a,b,c,_⟩ := syntax_paths h
    exact ⟨_,a,b,c⟩
  | invoke c =>
    obtain ⟨code,response,compiled,step,kind⟩ := executed h
    refine ⟨code,response,compiled,step,?_⟩
    rcases kind with ⟨a,b,_⟩ | ⟨v,test,a,b,_⟩
    · exact .inl ⟨a,b⟩
    · exact .inr ⟨v,test,a,b⟩

def Evidence (p : Program) (jobs : List Job) : Prop :=
  Origin p ∧ jobs.map Prod.fst = (expected p).history ∧ ∃ t : World,
    t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
    t.data.reports = [Async.undef] ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    (∀ n, (driver p).run n = some t ↔ (expected p).history.length ≤ n)

theorem evidence {p jobs} (h : PromiseSpec.Conforms (rules p) jobs) : Evidence p jobs := by
  obtain ⟨_,t,e⟩ := h.execution (implements p)
  obtain ⟨order,clear,done,quiet,clean⟩ := finished e
  exact ⟨origin e,history e,t,order,clear,done,quiet,clean,budget e⟩

def Interpreted (strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    PromiseSpec.Conforms (rules p) jobs ∧ Evidence p jobs

theorem interpreted_iff {strict source} : Interpreted strict source ↔ Pass strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,accepted,_⟩
    exact ⟨ts,p,lex,parsed,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨ts,p,jobs,lex,parsed,ok,evidence ok⟩

end JsProof.Test262.AsyncConstruct
