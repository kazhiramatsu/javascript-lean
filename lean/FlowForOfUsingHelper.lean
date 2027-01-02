import FlowForOfUsingWrites

/-!
The head read happens before iterator creation or method registration.
For the rejected async Script, subscribe the checker, adopt its result
and register the host reporter in the launching turn. The same FIFO VM
used by the disposer now processes six distinct kinds of client job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfUsingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Table)
open ForOf.Using (Hint Record AwaitState Visit value record method success)
variable {k : Hint} {env : Environment} {s t : Memory} {x n : Nat}
  {f : Closure} {stack rest : List Record} {jobs : List (Async.Job Nat)}

open ForOf.Using (Host Reaction Tasks Job reference host expected mainId subjectId outerId carrierId)
open ForOf.Lexical (temporary)

def headRead (old : Environment) : Code Memory (Answer × List Visit) :=
  (LexicalMemory.load (temporary old true)).bind fun result => .done (result,[])

theorem headRead_eq (old h) :
    effect (headRead old) h = (ForOf.Using.head h old).map
      fun (answer,u,seen) => ((answer,seen),u) := by
  rw [headRead,sequence,LexicalMemory.load_eq,ForOf.Using.head]
  cases ForOf.Lexical.load h (temporary old true) <;> rfl

theorem headRead_iff : Trace (headRead env) s (.referenceError,[]) s ↔
    ForOf.Using.head s env = some (.referenceError,s,[]) := by
  rw [Trace,trace_iff,headRead_eq]
  cases ForOf.Using.head s env with
  | none => constructor <;> intro eq <;> cases eq
  | some p =>
    obtain ⟨v,u,seen⟩ := p
    rw [Option.map_some,Option.some.injEq,Option.some.injEq]
    constructor <;> intro eq <;> cases eq <;> rfl

def subject (h : Memory) (old : Environment) : Query.Op Async.Outcome :=
  (isolate h (headRead old)).bind fun p =>
    match p.1.1 with
    | .referenceError => .done reference
    | .normal _ => .done success

theorem subject_eq (h old) :
    Query.eval (subject h old) = ForOf.Using.callback h old := by
  rw [subject,Query.bind,Query.run,headRead_eq,ForOf.Using.callback]
  cases ForOf.Using.head h old with
  | none => rfl
  | some p => obtain ⟨a,_,_⟩ := p; cases a <;> rfl

def install (t : Tasks) : Query.Op Host :=
  fetch (t.alloc.alloc.subscribe subjectId .relay) fun u =>
    fetch (u.alloc.subscribe carrierId .inspect) fun v =>
      let w := {v with queue := v.queue ++ [(Reaction.install,success)]}
      fetch (w.subscribe outerId .resume) fun z =>
        fetch (z.alloc.subscribe mainId .report) fun final => .done ⟨final,[]⟩

theorem install_eq (t) : Query.eval (install t) = ForOf.Using.install t := by
  rw [install,Query.lookup,ForOf.Using.install]
  cases t.alloc.alloc.subscribe subjectId .relay with
  | none => rfl
  | some u =>
    dsimp only [Bind.bind,Option.bind]
    rw [Query.lookup]
    cases u.alloc.subscribe carrierId .inspect with
    | none => rfl
    | some v =>
      dsimp only [Bind.bind,Option.bind]
      rw [Query.lookup]
      cases ({v with queue := v.queue ++ [(Reaction.install,success)]} : Tasks).subscribe outerId .resume with
      | none => rfl
      | some z =>
        dsimp only [Bind.bind,Option.bind]
        rw [Query.lookup]
        cases z.alloc.subscribe mainId .report <;> rfl

def launch (result : Async.Outcome) : Query.Op Host :=
  let s : Tasks := {}
  fetch (s.alloc.alloc.alloc.settle subjectId result) install

theorem launch_eq (result) : Query.eval (launch result) = ForOf.Using.launch result := by
  rw [launch,ForOf.Using.launch,ForOf.Using.start]
  dsimp only
  rw [Query.lookup]
  cases (({} : Tasks).alloc.alloc.alloc.settle subjectId result) with
  | none => rfl
  | some u => exact install_eq u

def Reported (h : Memory) (old : Environment) : Prop :=
  Trace (subject h old) () reference () ∧
    ∃ before after, Trace (launch reference) () before () ∧
      QueueComposition.Executes host before (expected reference success) after ∧
      after.reports = [[]] ∧ after.tasks.queue = [] ∧ after.tasks.unhandled = []

theorem reported_iff : Reported s env ↔ ForOf.Using.Done s env := by
  rw [Reported,ForOf.Using.Done,Trace,Query.trace,subject_eq]
  apply and_congr_right
  intro _
  apply exists_congr
  intro first
  apply exists_congr
  intro last
  rw [Trace,Query.trace,launch_eq,QueueComposition.executes_iff]

theorem report_unique {first last : Host} {seen : List Job} (ok : Reported s env)
    (init : Trace (launch reference) () first ())
    (run : QueueComposition.Executes host first seen last) :
    seen = expected reference success ∧ last.reports = [[]] ∧
      last.tasks.queue = [] ∧ last.tasks.unhandled = [] := by
  rw [Trace,Query.trace,launch_eq] at init
  exact ForOf.Using.unique (reported_iff.mp ok) init (QueueComposition.executes_iff.mp run)

end JsProof.Test262.ForOfUsingComposition
