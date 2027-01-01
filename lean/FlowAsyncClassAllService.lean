import FlowAsyncClassAllOuter

/-! The only link between the queues is an appended copy of the
    single outstanding outer reaction. Resumption verifies both its
    label and its complete payload before advancing that queue. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open AsyncElements (Job)
variable {m : System} {s : Machine}

def attach (q : Outside) : Code Unit :=
  .read fun s =>
  match q.ledger.queue with
  | [] => check q.complete (.write {s with outside := some q} (.done ()))
  | [(label,r)] =>
    let jobs := s.active.ledger.queue ++ [(.outer label,r)]
    .write {(s.setJobs jobs) with outside := some q} (.done ())
  | _ => .blocked "multiple outer reactions"

theorem attach_exact (q : Outside) : Done m (attach q) s (AsyncClassAll.attach s.active q) := by
  apply Goes.read
  rw [AsyncClassAll.attach]
  cases q.ledger.queue with
  | nil =>
    dsimp only [check]
    split
    · exact Goes.stop
    · exact Goes.blocked
  | cons task rest =>
    obtain ⟨label,r⟩ := task
    cases rest with
    | nil => exact Goes.stop
    | cons => exact Goes.blocked

def resume (label : Job) (r : Async.Outcome) : Code Unit :=
  .read fun s => demand s.outside fun q =>
    match q.ledger.queue with
    | [(j,v)] => check (j == label && v == r) (advanceOuter q label attach)
    | _ => .blocked "no matching outer reaction"

theorem resume_exact (label : Job) (r : Async.Outcome) :
    Done m (resume label r) s (AsyncClassAll.resume s.active s.outside label r) := by
  rw [AsyncClassAll.resume]
  apply Goes.read
  apply Goes.demand
  intro q
  cases q.ledger.queue with
  | nil => exact Goes.blocked
  | cons job rest =>
    obtain ⟨j,v⟩ := job
    cases rest with
    | cons => exact Goes.blocked
    | nil =>
      apply Goes.check
      apply Goes.advanceOuter
      exact fun t => attach_exact t

theorem Goes.batchCall (fit : active.Fits batchVM m) {c : BCode Unit}
    {k : Code Unit} {op : Option Batch} {f : Batch → Option Machine}
    (first : Updates c s.active op)
    (rest : ∀ b, Done m k {s with active := b} (f b)) :
    Done m ((active.lift id c).bind fun _ => k) s (op >>= f) := by
  intro t
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,u,call,tail⟩
    obtain ⟨⟨⟩,b,step,_,rfl⟩ := (fit.iff id).mp call
    rw [first.mp step]
    exact (rest b).mp tail
  · cases got : op with
    | none => intro bad; cases bad
    | some b => exact fun ok => ⟨(),_,fit.forward id (first.mpr got) rfl,(rest b).mpr ok⟩

def handler (expected : List Datum) : Turn → Code Unit
  | (.outer label,r) => resume label r
  | (task,r) =>
    .read fun s =>
      (active.lift id (perform s.outside.isSome expected (task,r))).bind fun _ => .done ()

theorem handler_exact (fit : active.Fits batchVM m) (expected : List Datum) (job : Turn) :
    Done m (handler expected job) s (AsyncClassAll.service expected s job.1 job.2) := by
  obtain ⟨task,r⟩ := job
  cases task with
  | outer label => exact resume_exact label r
  | _ =>
    unfold AsyncClassAll.service
    apply Goes.read
    apply Goes.batchCall fit (perform_exact _ _ _ _)
    exact fun _ => Goes.done

end JsProof.Test262.AsyncClassAllComposition
