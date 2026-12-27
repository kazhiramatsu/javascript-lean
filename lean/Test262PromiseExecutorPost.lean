import Test262PromiseExecutorExec

/-!
The sequence read from the source determines every accepted trial's exception behavior. Only successful then calls register listeners. The final queue is empty. Settling the pending source later enqueues exactly the reactions specified by the source schedule, in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseExecutor
def Trial.receives (x : Trial) := x.method.subscribes && !x.catches

def Trial.add (x : Trial) (index : Nat) (seen : List Nat) :=
  if x.receives then seen ++ [index] else seen

def schedule (index : Nat) (seen : List Nat) : List Trial → List Nat
  | [] => seen
  | x::xs => schedule (index+1) (x.add index seen) xs

variable {s t : Session} {x : Trial} {xs : List Trial}

theorem recorded {r : Completion} {events : List Event} (s : Session)
    (dispatch : route x r = some events) (observed : Observed x r) :
    (x.row s r events).registered = x.receives := by
  have iff := (x.row s r events).registered_iff
  change (x.row s r events).registered = true ↔ events = [.register] at iff
  rw [only_dependency dispatch] at iff
  unfold Trial.receives
  rw [observed.catches]
  have ext (a b : Bool) (eq : (a = true ↔ b = true)) : a = b := by
    cases a <;> cases b
    · rfl
    · cases eq.mpr rfl
    · cases eq.mp rfl
    · rfl
  apply ext
  rw [iff, Bool.and_eq_true]
  cases r.error with
  | none => exact ⟨fun h => ⟨h.1,rfl⟩,fun h => ⟨h.1,rfl⟩⟩
  | some => exact ⟨(fun h => by cases h.2),(fun h => by cases h.2)⟩

theorem Checked.frame (ok : Checked s x t) :
    t.rows.length = s.rows.length+1 ∧
    registrations t.rows = x.add s.rows.length (registrations s.rows) ∧
    (x.receives = false → t.tasks = s.tasks) := by
  obtain ⟨r,events,_,route,push,observed⟩ := ok
  obtain ⟨rows,stable⟩ := Session.pushed push
  have reg := recorded s route observed
  rw [rows,registrations,reg]
  exact ⟨rfl,rfl,fun no => stable (reg.trans no)⟩

theorem Checked.invariant {pending : Bool} (ok : Checked s x t)
    (inv : Invariant pending s) : Invariant pending t := by
  obtain ⟨_,_,_,_,push,_⟩ := ok
  exact inv.step push

theorem Checked.flags (ok : Checked s x t) :
    x.catches = false ↔ Ready (inputs x.body) := by
  obtain ⟨r,_,eval,_,_,observed⟩ := ok
  rw [observed.catches,← accepts,eval.exec]
  cases r.error <;> constructor <;> intro h <;> first | rfl | cases h

theorem Checked.failure (ok : Checked s x t) (caught : x.catches = true) :
    t.tasks = s.tasks ∧
    ∃ r, Boundary {} x.body r ∧ r.error.isSome = true ∧
      route x r = some [] ∧ Observed x r ∧ t.rows = x.row s r [] :: s.rows := by
  refine ⟨ok.frame.2.2 ?_,?_⟩
  · unfold Trial.receives
    rw [caught]
    exact Bool.and_false _
  · obtain ⟨r,events,eval,dispatch,push,observed⟩ := ok
    have failed := observed.catches.symm.trans caught
    have quiet := (no_effects_iff x r).mpr failed
    cases Option.some.inj (dispatch.symm.trans quiet)
    exact ⟨r,eval.boundary,failed,quiet,observed,(Session.pushed push).1⟩

theorem Checked.returned (ok : Checked s x t) (normal : x.catches = false) :
    ∃ r events, Boundary {} x.body r ∧ r.error = none ∧
      r.state.checkpoint = marks x.body ∧ r.state.cells = ⟨.callback,.callback⟩ ∧
      follow x.method x.argument = some events ∧ Observed x r ∧
      t.rows = x.row s r events :: s.rows := by
  obtain ⟨r,events,eval,dispatch,push,observed⟩ := ok
  have notError := observed.catches.symm.trans normal
  have ok : r.error = none := by
    cases e : r.error with
    | none => rfl
    | some => rw [e] at notError; cases notError
  rw [route,ok] at dispatch
  have full := full_effect eval (by intro f eq; rw [ok] at eq; cases eq)
  exact ⟨r,events,eval.boundary,ok,full.1,valid_callbacks eval ok,dispatch,observed,
    (Session.pushed push).1⟩

theorem Execution.complete {pending : Bool} (run : Execution s xs t)
    (inv : Invariant pending s) :
    Invariant pending t ∧ t.rows.length = s.rows.length + xs.length ∧
    registrations t.rows = schedule s.rows.length (registrations s.rows) xs := by
  induction run with
  | nil => exact ⟨inv,rfl,rfl⟩
  | cons first _ ih =>
    obtain ⟨safe,count,order⟩ := ih (first.invariant inv)
    obtain ⟨n,reg,_⟩ := first.frame
    rw [n] at count
    rw [n,reg] at order
    exact ⟨safe,by rw [count,List.length_cons,Nat.succ_add,Nat.add_succ],order⟩

theorem Execution.every (run : Execution s xs t) :
    ∀ x ∈ xs, ∃ before after, Checked before x after := by
  induction run with
  | nil => intro x h; cases h
  | cons step _ ih =>
    intro x h
    cases h with
    | head => exact ⟨_,_,step⟩
    | tail _ rest => exact ih x rest

theorem Execution.unique {u : Session} (left : Execution s xs t) (right : Execution s xs u) :
    t = u := by
  have eq := Option.some.inj (((execute_iff _ _ _).mpr left).symm.trans ((execute_iff _ _ _).mpr right))
  exact (Prod.mk.inj eq).2

structure File.Post (f : File) (s : Session) : Prop where
  complete : Invariant f.pending s
  rows : s.rows.length = f.trials.length
  seen : s.rows ≠ []
  order : registrations s.rows = schedule 0 [] f.trials
  classified : ∀ x ∈ f.trials, x.catches = false ↔ Ready (inputs x.body)
  effects : ∀ x ∈ f.trials, ∃ before after, Checked before x after

theorem File.Success.post {f : File} {s : Session} (ok : f.Success s) : f.Post s := by
  obtain ⟨nonempty,run⟩ := ok
  obtain ⟨safe,n,order⟩ := run.complete (initial _)
  have blank : (start f.pending).rows = [] := by cases f.pending <;> rfl
  rw [blank,List.length_nil,Nat.zero_add] at n
  rw [blank] at order
  refine ⟨safe,n,?_,order,?_,run.every⟩
  · intro e
    rw [e] at n
    have empty := List.length_eq_zero_iff.mp n.symm
    rw [empty] at nonempty
    cases nonempty
  · intro x mem
    obtain ⟨_,_,checked⟩ := run.every x mem
    exact checked.flags

theorem File.Post.subsequent {f : File} {s : Session} (post : f.Post s)
    (pending : f.pending = true) (r : Async.Outcome) (valid : r.supported = true) :
    (s.tasks.settle 0 r).map Async.State.queue = some (Async.jobs (schedule 0 [] f.trials) r) := by
  have inv := post.complete
  rw [pending] at inv
  rw [← post.order]
  exact inv.deliver r valid

end JsProof.Test262.PromiseExecutor
