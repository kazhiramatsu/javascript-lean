import Test262AsyncNullReport

/-!
asyncTest starts exactly one async function. The first next result is
ordinary and already available. Await schedules the resume reaction and
asyncTest subscribes to the still-pending function promise. Closing here
has no callable return method and cannot introduce another await.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open AsyncClose (Store)
open AsyncEdge (Driver)
open Async (Outcome unitResult)

inductive Tag where
  | resume
  | helper
  deriving DecidableEq

abbrev Job := Async.Job Tag

structure Snapshot where
  slot : Values.Number
  heap : Store
  report : Report

inductive Phase where
  | pulling (heap : Store)
  | waiting (seen : Snapshot)
  | notified (seen : Snapshot) (value : Async.Value)

abbrev World := AsyncEdge.World Tag Phase
abbrev Action := Option (Phase × List (AsyncEdge.Op Tag))

def ready := Outcome.fulfilled (.object 4)

def launch (p : Program) : Action := do
  let h ← beginNext p {}
  return (.pulling h,[.alloc,.alloc,.settle 1 ready,.on 1 .resume,.alloc,.on 0 .helper])

def resume (p : Program) (h : Store) (r : Outcome) : Action := do
  guard (r = ready)
  let (slot,.done exit,t) ← afterNext p h | none
  let result ← observe p t.extra exit
  return (.waiting ⟨slot,t,result⟩,[.settle 0 result.result])

def helper (seen : Snapshot) (r : Outcome) : Action := do
  guard (r = seen.report.result)
  return (.notified seen (forward r),[.settle 2 unitResult])

def dispatch (p : Program) : Phase → Job → Action
  | .pulling h,(.resume,r) => resume p h r
  | .waiting seen,(.helper,r) => helper seen r
  | _,_ => none

def accepted : Phase → Bool
  | .notified _ v => decide (v = Async.undef)
  | _ => false

def Program.driver (p : Program) : Driver Tag Phase :=
  ⟨launch p,fun _ => dispatch p,accepted⟩

def Program.check (p : Program) := p.driver.check 2

def summary (p : Program) : Snapshot :=
  ⟨Values.Number.ofNat p.value,closed p {},report p⟩

def Invariant (p : Program) : Phase → Prop
  | .pulling h => h = opened p {}
  | .waiting seen => seen = summary p
  | .notified seen v => seen = summary p ∧ v = forward (report p).result

def path (p : Program) : Phase → List Job
  | .pulling _ => []
  | .waiting _ => [(.resume,ready)]
  | .notified .. => [(.resume,ready),(.helper,(report p).result)]

theorem started {p : Program} {s ops} (h : launch p = some (s,ops)) :
    Invariant p s ∧ path p s = [] := by
  rw [launch,reached_next] at h
  cases h
  exact ⟨rfl,rfl⟩

theorem resumed (p : Program) :
    resume p (opened p {}) ready =
      some (.waiting (summary p),[.settle 0 (report p).result]) := by
  unfold resume
  rw [reached_break]
  dsimp only [guard,ite_eq_left rfl,Bind.bind,Option.bind,pure,Pure.pure]
  rw [observation]
  rfl

theorem advanced {p : Program} {s t : Phase} {j : Job} {ops}
    (h : dispatch p s j = some (t,ops)) (inv : Invariant p s) :
    Invariant p t ∧ path p t = path p s ++ [j] := by
  obtain ⟨tag,r⟩ := j
  cases s <;> cases tag <;> dsimp only [dispatch] at h <;> try cases h
  · rename_i heap
    change heap = opened p {} at inv
    subst heap
    have hr : r = ready := by
      unfold resume at h
      obtain ⟨_,guarded,_⟩ := AsyncEdge.bind_some h
      exact AsyncEdge.guard_true guarded
    subst r
    rw [resumed] at h
    cases h
    exact ⟨rfl,rfl⟩
  · rename_i seen
    change seen = summary p at inv
    subst seen
    unfold helper at h
    obtain ⟨_,guarded,step⟩ := AsyncEdge.bind_some h
    have hr := AsyncEdge.guard_true guarded
    subst r
    cases step
    exact ⟨⟨rfl,rfl⟩,rfl⟩

end JsProof.Test262.AsyncNull
