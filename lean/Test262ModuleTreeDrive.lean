import Test262ModuleTreeExecute

/-!
A single FIFO for all the modules in the graph. Entries that
synchronously finish a child can release the parent in the same job.
The relation for a completed run has no execution bound and has a
unique terminal state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open ModuleAsync (V Outcome normal)
open Objects

def pop (s : World) (tail : List Job) :=
  {s with engine := {s.engine with queue := tail}}

def react (ctx : Context) (s : World) : Job → Option World
  | (.resume f cont,r) => do
    let t ← write (log s (.resume f.owner.name)) f.owner cont r
    segment ctx f.owner f.capability f.rest t
  | (.fulfilled owner,.fulfilled (.scalar .undef)) => finish ctx s owner
  | (.change loc value child,.fulfilled _) => do
    let t ← assign s loc (.scalar value)
    settle (log t (.change loc)) child (.fulfilled (.scalar value))
  | (.later ref expected child,.fulfilled _) => do
    let v ← read s ref
    let ok := v.same (.scalar expected)
    let t := log {s with checks := ok :: s.checks} (.observe ok)
    let r := if ok then normal else Async.Outcome.rejected (.testError 0)
    settle t child r
  | (.report child,r) => settle (report s r.isRejection) child normal
  | _ => none

-- Starting an unblocked ancestor is part of the fulfillment job and
-- precedes the next queued reaction. Initial entry of a synchronous
-- root follows the same rule after the dependency traversal.
inductive Turn where
  | stop
  | root
  | job (current : Job) (tail : List Job)
  deriving Repr

def pick (ctx : Context) (s : World) : Turn :=
  if s.failed then .stop
  else if unblock ctx s then .root
  else match s.engine.queue with
    | [] => .stop
    | j :: tail => .job j tail

def progress (ctx : Context) (s : World) : Turn → Option World
  | .stop => none
  | .root => start ctx s ctx.root
  | .job j tail => react ctx (pop s tail) j

def drive (ctx : Context) : Nat → World → Option World
  | 0,_ => none
  | n+1,s =>
    match pick ctx s with
    | .stop => some s
    | t => progress ctx s t >>= drive ctx n

inductive Drives (ctx : Context) : World → World → Prop where
  | stop : pick ctx s = .stop → Drives ctx s s
  | step : pick ctx s = turn → progress ctx s turn = some t → Drives ctx t last → Drives ctx s last

theorem driven {ctx fuel s last} (ok : drive ctx fuel s = some last) : Drives ctx s last := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    cases chosen : pick ctx s with
    | stop => rw [chosen] at ok; cases ok; exact .stop chosen
    | root =>
      rw [chosen] at ok
      obtain ⟨mid,h,next⟩ := Assign.bind_some_iff.mp ok
      exact .step chosen h (ih next)
    | job j js =>
      rw [chosen] at ok
      obtain ⟨mid,h,next⟩ := Assign.bind_some_iff.mp ok
      exact .step chosen h (ih next)

theorem Drives.unique {ctx s a b} (x : Drives ctx s a) (y : Drives ctx s b) : a = b := by
  induction x generalizing b with
  | stop hx =>
    cases y with
    | stop => rfl
    | step hy h => cases hx.symm.trans hy; contradiction
  | step hx h _ ih =>
    cases y with
    | stop hy => cases hy.symm.trans hx; contradiction
    | step hy h' rest =>
      cases hx.symm.trans hy
      cases Option.some.inj (h.symm.trans h')
      exact ih rest

theorem pick_root {ctx s} (h : pick ctx s = .root) :
    s.failed = false ∧ s.pending = [] ∧ ctx.root.name ∉ s.started := by
  unfold pick at h
  cases failed : s.failed with
  | true => rw [failed] at h; contradiction
  | false =>
    rw [failed] at h
    cases free : unblock ctx s with
    | true => exact ⟨rfl,root_waits free⟩
    | false =>
      rw [free] at h
      cases q : s.engine.queue <;> rw [q] at h <;> contradiction

theorem next_job {ctx s j tail} (h : pick ctx s = .job j tail) :
    s.engine.queue = j :: tail ∧ unblock ctx s = false := by
  unfold pick at h
  cases failed : s.failed with
  | true => rw [failed] at h; contradiction
  | false =>
    rw [failed] at h
    cases free : unblock ctx s with
    | true => rw [free] at h; contradiction
    | false =>
      rw [free] at h
      cases q : s.engine.queue with
      | nil => rw [q] at h; contradiction
      | cons x xs =>
        rw [q] at h
        cases h
        exact ⟨rfl,rfl⟩

end JsProof.Test262.ModuleTree
