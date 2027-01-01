import FlowPromiseTailDispatch
import FlowTraceFile
import Test262PromiseTail

/-! Capture the state after the first sibling even independently of a
successful observer. A clean report from that observer can coexist with
an unhandled rejection from the first sibling. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)

def First (f : File) (t : State) :=
  ∃ s, LinearJobs.Launch.Cut (launch f) (processor f) {} () s 1 t

theorem first_iff (seed : Bool) (b : Siblings) (t : State) :
    First (.siblings seed b) t ↔ firstSibling seed b = some t := by
  let f := File.siblings seed b
  constructor
  · rintro ⟨s,h⟩
    rw [LinearJobs.Launch.cut_iff,← runs_iff,store_iff,launch_eq,LinearJobs.prefix_succ] at h
    obtain ⟨start,u,step,done⟩ := h
    cases LinearJobs.prefix_zero.mp done
    rw [firstSibling]
    dsimp only
    rw [start]; exact step
  · intro ok
    obtain ⟨s,start,step⟩ := Async.bind_some (x := f.launch) (f := f.engine.step) ok
    refine ⟨s,?_⟩
    rw [LinearJobs.Launch.cut_iff,← runs_iff,store_iff,launch_eq,LinearJobs.prefix_succ]
    exact ⟨start,t,step,LinearJobs.prefix_zero.mpr rfl⟩

theorem first_checkpoint (seed : Bool) (b : Siblings) :
    ∃ t, First (.siblings seed b) t ∧ siblingView t =
      expectedView (b.action (Async.outcome seed Async.undef)) := by
  have h := first_effect seed b
  cases ran : firstSibling seed b with
  | none => rw [ran] at h; cases h
  | some u =>
    rw [ran] at h
    exact ⟨u,(first_iff ..).mpr ran,Option.some.inj h⟩

structure Trace (asyncMode diagnostic : Bool) (f : File) (t : State) : Prop where
  mode : f.asynchronous = asyncMode
  reason : f.after.isRejection = diagnostic
  schedule : ∃ s jobs, Run f s jobs t
  outcome : t.summary = f.expected

theorem trace_iff (a d : Bool) (f : File) (t : State) :
    Trace a d f t ↔ f.Result a d t := by
  constructor
  · rintro ⟨m,r,⟨s,js,h⟩,ok⟩
    exact ⟨m,r,⟨s,js,(run_iff ..).mp h⟩,ok⟩
  · rintro ⟨m,r,⟨s,js,h⟩,ok⟩
    exact ⟨m,r,⟨s,js,(run_iff ..).mpr h⟩,ok⟩

theorem verify_iff (a d : Bool) (f : File) : f.verify a d = true ↔ ∃ t, Trace a d f t := by
  rw [File.verify_iff]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mpr h⟩,fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mp h⟩⟩

theorem Trace.siblings {seed : Bool} {b : Siblings} {t : State}
    (h : Trace true true (.siblings seed b) t) :
    ∃ u, First (.siblings seed b) u ∧ u.world.tasks.queue.map label = [.sibling 2] ∧
      u.world.host.reports = [] ∧ u.world.tasks.unhandled = [1] ∧
      t.world.host.reports = [Async.undef] ∧ t.world.tasks.unhandled = [1] := by
  obtain ⟨u,cut,e⟩ := first_checkpoint seed b
  obtain ⟨op,_,_,report,reject,_⟩ := second_after_error ((trace_iff ..).mp h)
  rw [expectedView,op,ite_eq_left rfl] at e
  rw [siblingView,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at e
  exact ⟨u,cut,e.2.2.2,e.2.2.1,e.2.1,report,reject⟩

def Verified (a d : Bool) := TraceFile.Pass lexAll parse (Trace a d)
def Pass := Verified false false
def Diagnostic (a : Bool) := Verified a true

variable {src header body effective : String} {ts : Tokens} {f : File}
  {asynchronous diagnostic strict : Bool}

theorem verified_iff :
    Verified asynchronous diagnostic strict effective ↔
      PromiseTail.Verified asynchronous diagnostic strict effective :=
  TraceFile.transport (trace_iff asynchronous diagnostic)

theorem pass_iff : Pass strict effective ↔ PromiseTail.Pass strict effective := verified_iff

theorem diagnostic_iff : Diagnostic asynchronous strict effective ↔
    PromiseTail.Diagnostic asynchronous strict effective := verified_iff

theorem verified (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.verify asynchronous diagnostic = true) (strict : Bool) :
    Verified asynchronous diagnostic strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (verify_iff ..) ok strict

theorem pass (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.check = true) (strict : Bool) : Pass strict (script strict src) :=
  verified bind comment tokens parsed ok strict

theorem diagnose (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f)
    (ok : f.diagnostic asynchronous = true) (strict : Bool) :
    Diagnostic asynchronous strict (script strict src) :=
  verified bind comment tokens parsed ok strict

end JsProof.Test262.PromiseTailComposition
