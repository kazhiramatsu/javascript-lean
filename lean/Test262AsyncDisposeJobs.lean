import Test262AsyncDisposeRequest

/-!
Native-promise projection of asyncHelpers.js. Keep separate jobs for
adopting the assertion promise, forwarding a settlement, checking the
constructor, resuming await and reporting successful completion.
Capabilities private to the harness have no observable object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

def reserve (h : World) : Nat × World := (h.extra.tasks.fresh,withTasks h h.extra.tasks.alloc)

def enqueue (h : World) (job : Async.Job Reaction) :=
  withTasks h {h.extra.tasks with queue:=List.append h.extra.tasks.queue [job]}

def forward (h : World) (src dst : Nat) : Option World :=
  let (unused,t) := reserve h
  subscribe t src (.forward dst unused)

def rejects (h : World) (src : Cap) (dst : Nat) : Option World := do
  guard (getValue h src.address (key "then") = some (.object thenFn))
  let (carrier,s) := reserve h
  guard (getValue s src.address (key "then") = some (.object thenFn))
  let t ← forward s src.promise carrier
  let (checked,u) := reserve t
  let v ← subscribe u carrier (.checkError checked)
  -- Promise resolve queues NewPromiseResolveThenableJob.
  return enqueue v (.install checked dst,success)

def observed (p : Plan) (s : Data) : List V :=
  if p.raises then [num s.count] else [flag s.called,s.arguments]

def fire (p : Plan) (expected : List V) (h : World)
    (job : Async.Job Reaction) : Option World := do
  match job with
  | (.unwrap dst,out) => settle h dst (project out)
  | (.forward dst unused,out) =>
    let t ← settle h dst out
    settle t unused success
  | (.install src dst,.fulfilled (.scalar .undef)) => forward h src dst
  | (.checkError checked,.rejected (.object reason)) =>
    guard (getValue h reason (key "constructor") = some (.object catchCtor))
    let approved := List.append h.extra.approvals [reason]
    settle {h with extra:={h.extra with approvals:=approved}} checked success
  | (.resume main,.fulfilled (.scalar .undef)) =>
    let values := observed p h.extra
    guard (values = expected)
    let seen := List.append h.extra.assertions values
    settle {h with extra:={h.extra with assertions:=seen}} main success
  | (.done unused,.fulfilled (.scalar .undef)) =>
    let reports := List.append h.extra.reports [[]]
    settle {h with extra:={h.extra with reports:=reports}} unused success
  | _ => none

def pop (h : World) (job : Async.Job Reaction) (rest : List (Async.Job Reaction)) : World :=
  let t := withTasks h {h.extra.tasks with queue:=rest}
  {t with extra:={t.extra with deliveries:=List.append t.extra.deliveries [job]}}

def drain (p : Plan) (want : List V) : Nat → World → Option World
  | 0,h => if h.extra.tasks.queue.isEmpty then some h else none
  | fuel+1,h => match h.extra.tasks.queue with
    | [] => some h
    | job::rest => do
      let t ← fire p want (pop h job rest) job
      drain p want fuel t

inductive Drained (p : Plan) (want : List V) : World → World → Prop where
  | empty {h} (stopped : h.extra.tasks.queue = []) : Drained p want h h
  | step {h job jobs t u} (fifo : h.extra.tasks.queue = job::jobs)
      (next : fire p want (pop h job jobs) job = some t)
      (tail : Drained p want t u) : Drained p want h u

theorem drained {p want n h t} (ok : drain p want n h = some t) : Drained p want h t := by
  induction n generalizing h with
  | zero =>
    rw [drain] at ok
    cases eq : h.extra.tasks.queue with
    | nil => rw [eq] at ok;cases ok;exact .empty eq
    | cons => rw [eq] at ok;cases ok
  | succ n ih =>
    rw [drain] at ok
    cases eq : h.extra.tasks.queue with
    | nil => rw [eq] at ok;cases ok;exact .empty eq
    | cons =>
      rw [eq] at ok
      obtain ⟨_,step,tail⟩ := unpack ok
      exact .step eq step (ih tail)

theorem Drained.unique {p want h t u} (one : Drained p want h t)
    (other : Drained p want h u) : t = u := by
  induction one with
  | empty stop =>
    cases other with
    | empty => rfl
    | step fifo => cases stop.symm.trans fifo
  | step fifo ran _ ih =>
    cases other with
    | empty stop => cases stop.symm.trans fifo
    | step first second tail =>
      cases fifo.symm.trans first
      cases ran.symm.trans second
      exact ih tail

theorem Drained.finished {p want h t} (one : Drained p want h t) :
    t.extra.tasks.queue = [] := by
  induction one with
  | empty stop => exact stop
  | step _ _ _ ih => exact ih

end JsProof.Test262.AsyncDispose
