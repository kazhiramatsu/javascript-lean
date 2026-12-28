import Test262AsyncReentryReadRules

/-!
Synchronous clients can leave jobs to run after the Script completes.
For a caught request, rescue forwards normal values and reports only a
rejection. The final handler reports either outcome.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncReentry
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

abbrev Job := Async.Job Task

inductive Dispatch (p : Program) (f : Nat) (a : Actor) : Job → Actor → List Op → Prop
  | resume {id k out t ops} : Continue p f a id (AsyncGeneratorQueue.resume id k out) t ops →
      Dispatch p f a (.awaitValue id k,out) t ops
  | inspect {dst out t ops} : Inspect a dst p out t ops → Dispatch p f a (.inspect dst,out) t ops
  | first {dst out t ops} : First f a out dst p t ops → Dispatch p f a (.first dst,out) t ops
  | middle {dst out t} : Middle a out dst p t →
      Dispatch p f a (.middle dst,out) t [.settle dst unitResult]
  | last {id dst out t} : Last a out id p t →
      Dispatch p f a (.last id dst,out) t [.settle dst unitResult]
  | forwarded {inner dst v} :
      Dispatch p f a (.rescue inner dst,.fulfilled v) a [.settle dst (.fulfilled v)]
  | caught {inner dst e} :
      Dispatch p f a (.rescue inner dst,.rejected e)
        {a with reports := a.reports ++ [e]} [.settle dst unitResult]
  | fulfillment {dst v} :
      Dispatch p f a (.report dst,.fulfilled v)
        {a with reports := a.reports ++ [v]} [.settle dst unitResult]
  | rejection {dst e} :
      Dispatch p f a (.report dst,.rejected e)
        {a with reports := a.reports ++ [e]} [.settle dst unitResult]

theorem dispatch_iff {p f a j t ops} :
    dispatch p f a j = some (t,ops) ↔ Dispatch p f a j t ops := by
  constructor
  · intro h
    obtain ⟨task,out⟩ := j
    cases task with
    | awaitValue => exact .resume (continue_iff.mp h)
    | inspect => exact .inspect (inspect_iff.mp h)
    | first => exact .first (first_iff.mp h)
    | middle =>
      obtain ⟨seen,rfl⟩ := middle_iff.mp h
      exact .middle seen
    | last =>
      obtain ⟨seen,rfl⟩ := last_iff.mp h
      exact .last seen
    | rescue =>
      cases out <;> cases h
      · exact .forwarded
      · exact .caught
    | report =>
      cases out <;> cases h
      · exact .fulfillment
      · exact .rejection
  · intro h
    cases h with
    | resume ok => exact continue_iff.mpr ok
    | inspect ok => exact inspect_iff.mpr ok
    | first ok => exact first_iff.mpr ok
    | middle ok => exact middle_iff.mpr ⟨ok,rfl⟩
    | last ok => exact last_iff.mpr ⟨ok,rfl⟩
    | _ => rfl

inductive Reaction (p : Program) (f : Nat) (a : Actor) (j : Job) : Actor → List Op → Prop
  | record {b ops} : Dispatch p f a j b ops →
      Reaction p f a j {b with history := a.history ++ [mark j]} ops

theorem reaction_iff {p f a j t ops} :
    next p f a j = some (t,ops) ↔ Reaction p f a j t ops := by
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
  accept a := view a = expected p

theorem implements (p : Program) : PromiseSpec.Implements (driver p) (rules p) :=
  ⟨fun _ _ => initial_iff,fun _ _ _ _ _ => reaction_iff,fun _ => decide_eq_true_iff⟩

def Evidence (p : Program) (jobs : List Job) : Prop :=
  jobs.map mark = (expected p).history ∧ ∃ t : World,
    t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
    t.data.reports = (if p.asyncFlag then [Async.undef] else []) ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧ Checked t.data ∧
    (∀ n, (driver p).run n = some t ↔ (expected p).history.length ≤ n)

theorem evidence {p jobs} (h : PromiseSpec.Conforms (rules p) jobs) : Evidence p jobs := by
  obtain ⟨_,t,e⟩ := h.execution (implements p)
  obtain ⟨order,empty⟩ := ordered e
  obtain ⟨done,quiet,clean⟩ := done_once e
  exact ⟨schedule e,t,order,empty,done,quiet,clean,checks_true e,exact_budget e⟩

def Interpreted (asyncFlag strict : Bool) (source : String) :=
  ∃ ts p jobs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    p.asyncFlag = asyncFlag ∧ PromiseSpec.Conforms (rules p) jobs ∧ Evidence p jobs

theorem interpreted_iff {asyncFlag strict source} :
    Interpreted asyncFlag strict source ↔ Pass asyncFlag strict source := by
  constructor
  · rintro ⟨ts,p,jobs,lex,parsed,mode,accepted,_⟩
    exact ⟨ts,p,lex,parsed,mode,(PromiseSpec.passes_iff (implements p)).mpr ⟨jobs,accepted⟩⟩
  · rintro ⟨ts,p,lex,parsed,mode,h⟩
    obtain ⟨jobs,ok⟩ := (PromiseSpec.passes_iff (implements p)).mp h
    exact ⟨ts,p,jobs,lex,parsed,mode,ok,evidence ok⟩

end JsProof.Test262.AsyncReentry
