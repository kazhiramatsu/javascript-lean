import FlowAsyncFromClient
import Test262AsyncFromSync

/-! Both the synchronous promise-shape probe and asynchronous clients
begin with the first request. The end state and complete FIFO job list
are retained. Only the admissible checker has a fixed budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
open AsyncFromSync (Kind ClientLog World Observation Generator unit)

def launch (p : AsyncFromSync.Program) : Action :=
  (request p.generator AsyncFromSync.next).bind fun id =>
    match p.use with
    | .promise => Flow.Linear.modify fun s =>
        AsyncFromSync.record s (.native (s.tasks.lookup id).isSome)
    | .single e => chain id (.compare e false) .notify
    | .nested q e => chain id (.openNested q e) .rescue

def empty : World := {extra := {}}

theorem launch_eq (p : AsyncFromSync.Program) :
    store (launch p) empty = p.start := by
  rw [launch,store_bind,request_eq,AsyncFromSync.Program.start]
  unfold empty
  cases Machine.request ({extra := {}} : World) p.generator AsyncFromSync.next with
  | none => rfl
  | some pair =>
    cases p.use with
    | promise => rfl
    | single | nested => exact chain_eq _ _ _ _

abbrev Run (p : AsyncFromSync.Program) :=
  Trace (client_ok p.generator) (launch p) p.post empty

variable {p : AsyncFromSync.Program} {s t : World} {jobs : List (Job AsyncFromSync.Kind)}

theorem run_iff : Run p s jobs t ↔
    p.start = some s ∧ Reactions.Runs p.machine s jobs t ∧ AsyncFromSync.Post p t := by
  rw [Run,trace_iff,launch_eq,p.post_iff]; rfl

theorem Run.events (h : Run p s jobs t) :
    t.tasks.queue = [] ∧ t.active = none ∧ t.events = p.steps.flatMap Step.events ∧
      t.extra.reactions = p.reactions ∧ t.results = p.steps.map Step.result := by
  have post := (run_iff.mp h).2.2
  exact ⟨h.quiet,post.idle,post.ordered,post.reactions,post.settled⟩

theorem within_iff (p : AsyncFromSync.Program) (n : Nat) :
    p.checkWithin n = true ↔ ∃ s jobs t, Run p s jobs t ∧ jobs.length ≤ n := by
  rw [p.check_iff]
  constructor
  · rintro ⟨s,jobs,t,start,ran,post,le⟩
    exact ⟨s,jobs,t,run_iff.mpr ⟨start,ran,post⟩,le⟩
  · rintro ⟨s,jobs,t,h,le⟩
    obtain ⟨start,ran,post⟩ := run_iff.mp h
    exact ⟨s,jobs,t,start,ran,post,le⟩

def Passed (p : AsyncFromSync.Program) := ∃ s jobs t, Run p s jobs t

theorem passed_iff : Passed p ↔ p.Pass := by
  constructor
  · rintro ⟨s,jobs,t,h⟩
    obtain ⟨start,ran,post⟩ := run_iff.mp h
    exact ⟨s,jobs,t,start,ran,post,h.quiet⟩
  · rintro ⟨s,jobs,t,start,ran,post,_⟩
    exact ⟨s,jobs,t,run_iff.mpr ⟨start,ran,post⟩⟩

def Pass (asyncFlag strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncFromSync.lexAll strict effective ts ∧ AsyncFromSync.parse ts = some p ∧
    p.asynchronous = asyncFlag ∧ Passed p

theorem pass_iff {asyncFlag strict : Bool} {effective : String} :
    Pass asyncFlag strict effective ↔ AsyncFromSync.Pass asyncFlag strict effective := by
  constructor
  · rintro ⟨ts,p,input,parsed,mode,h⟩; exact ⟨ts,p,input,parsed,mode,passed_iff.mp h⟩
  · rintro ⟨ts,p,input,parsed,mode,h⟩; exact ⟨ts,p,input,parsed,mode,passed_iff.mpr h⟩

theorem pass {src header body : String} {ts : AsyncFromSync.Tokens}
    {p : AsyncFromSync.Program} {asyncFlag : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncFromSync.lexAll body = .ok ts) (read : AsyncFromSync.parse ts = some p)
    (ok : AsyncFromSync.checkFor asyncFlag p = true) (strict : Bool) :
    Pass asyncFlag strict (script strict src) :=
  pass_iff.mpr (AsyncFromSync.pass bind comment tokens read ok strict)

end JsProof.Test262.FromSyncComposition
