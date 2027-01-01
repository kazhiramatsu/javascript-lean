import FlowPromiseTailLaunch
import FlowPromiseTailCleanup
import FlowPromiseTailSibling
import FlowLinearOrder
import Test262PromiseTailRun

/-! Reactions are selected by the actual queue head. The expected order
constrains every dequeue, including assimilations added by later jobs. -/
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

def restore (j : Job) : Task Unit :=
  core.lift id (AsyncPromiseFinallyComposition.native j)

theorem restore_eq (j : Job) (s : State) : store (restore j) s = recover s j := by
  rw [restore,lift_store,AsyncPromiseFinallyComposition.native_eq,recover]
  dsimp only [core,projection]
  cases s.core.native j <;> rfl

def respond (f : File) : Action → Task Unit
  | .cleanup cap old => match f with
    | .cleanup _ reject _ => finallyBody cap old reject
    | _ => .blocked "missing cleanup"
  | .sibling cap r => match f with
    | .siblings _ b => siblingCall b cap r
    | _ => .blocked "missing sibling"
  | .assimilate dest id => assimilating dest id
  | .native j => restore j

theorem respond_eq (f : File) (a : Action) (s : State) :
    store (respond f a) s = dispatch f s a := by
  cases a with
  | cleanup => cases f <;> first | rfl | exact finally_eq ..
  | sibling => cases f <;> first | rfl | exact sibling_eq ..
  | assimilate => exact assimilating_eq ..
  | native => exact restore_eq ..

def job (f : File) (j : Job) : Task Unit := fetch (decode j) (respond f.withoutTests)

theorem job_eq (f : File) (j : Job) (s : State) :
    store (job f j) s = handle f.withoutTests s j := by
  rw [job,store_fetch,handle]
  cases decode j with
  | none => rfl
  | some => exact respond_eq ..

def processor (f : File) (_ : Unit) : LinearJobs.Processor State Job where
  fifo := f.engine
  handle := job f
  job j s t := by rw [← runs_iff,store_iff,job_eq]; rfl

def Run (f : File) (s : State) (jobs : List Job) (t : State) :=
  LinearJobs.Launch.Ordered (launch f) (processor f) label f.order {} () s jobs t

theorem run_iff (f : File) (s : State) (jobs : List Job) (t : State) :
    Run f s jobs t ↔ f.launch = some s ∧ Reactions.Runs f.engine s jobs t ∧
      jobs.map label = f.order := by
  rw [Run,LinearJobs.Launch.ordered_iff,← runs_iff,store_iff,launch_eq]
  exact Iff.rfl

theorem Run.cut {f : File} {s t : State} {jobs : List Job} (h : Run f s jobs t)
    (n : Nat) :
    (∃ v, LinearJobs.Launch.Cut (launch f) (processor f) {} () s n v ∧
      Reactions.Runs f.engine v (jobs.drop n) t ∧ (jobs.drop n).map label = f.order.drop n) ↔
      n ≤ f.order.length := by
  rw [← LinearJobs.Launch.Ordered.pause h]
  constructor
  · rintro ⟨v,p,_⟩; exact ⟨v,p⟩
  · rintro ⟨v,p⟩; exact ⟨v,p,LinearJobs.Launch.Ordered.resume h p⟩

theorem Run.cost {f : File} {s t : State} {jobs : List Job} (h : Run f s jobs t)
    (n : Nat) : f.engine.run s n = some t ↔ f.order.length ≤ n :=
  LinearJobs.Launch.Ordered.cost h

end JsProof.Test262.PromiseTailComposition
