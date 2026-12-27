import Test262DynamicNativePromise
import Test262ModuleImportSpaceJobs

/-!
Keep both import capabilities and all chained promises distinct. The inner import may have settled by the time its default export is awaited. In that case the async callback resumes before the adoption job. A still-pending import allows the adoption job to register first. The explicit FIFO queue distinguishes the two paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open Async (Outcome)
open ModuleDynamic (returned)
open ModuleImportSpace (result)

inductive Reaction where
  | invoke | resume | adopt | forward | done
  deriving Repr, DecidableEq

abbrev Engine := Async.State Reaction

inductive Timing where
  | innerFirst | outerFirst | beforeAdoption | afterAdoption
  deriving Repr, DecidableEq

def Timing.ready : Timing → Bool
  | .innerFirst | .outerFirst => true
  | _ => false

def outer : Outcome := .fulfilled (.object 0)
def inner : Outcome := .fulfilled (.object 1)

-- Addresses are reserved by role in the projected table. Identities
-- never depend on whether the loader started before attaching then.
-- 0 and 1 are the imports. 2 is the first chain result and 3 is the
-- Script's final promise. The async function creates promise 4.
def subscribed : Option Engine := do
  let e : Engine := {}
  let e ← e.alloc.alloc.alloc.subscribe 0 .invoke
  e.alloc.subscribe 2 .done

def startJobs (timing : Timing) : Option Engine := do
  let e ← subscribed
  match timing with
  | .innerFirst => (← e.settle 1 inner).settle 0 outer
  | .outerFirst => (← e.settle 0 outer).settle 1 inner
  | .beforeAdoption | .afterAdoption => e.settle 0 outer

def launch (e : Engine) (id : Nat) : Option Engine := do
  let [(.invoke,.fulfilled (.object 0))] := e.queue | none
  let e := {e with queue := []}
  let 3 ← DynamicNativePromise.inspect e id true | none
  let reused ← DynamicNativePromise.resolve e id
  let e ← e.alloc.subscribe reused .resume
  return {e with queue := e.queue ++ [(.adopt,.fulfilled (.promise 4))]}

def adopt (e : Engine) : Option Engine := do
  let (.adopt,.fulfilled (.promise id)) :: rest := e.queue | none
  {e with queue := rest}.alloc.subscribe id .forward

def resume (e : Engine) (passed : Bool) : Option Engine := do
  let (.resume,.fulfilled (.object 1)) :: rest := e.queue | none
  {e with queue := rest}.settle 4 (result passed)

def proceed (time : Timing) (s : Engine) (passed : Bool) : Option Engine := do
  match time with
  | .innerFirst | .outerFirst => adopt (← resume s passed)
  | .beforeAdoption => resume (← adopt (← s.settle 1 inner)) passed
  | .afterAdoption => resume (← (← adopt s).settle 1 inner) passed

def forward (s : Engine) : Option Engine := do
  let [(.forward,out)] := s.queue | none
  let e ← {s with queue := []}.settle 2 out
  e.settle 5 returned

structure Report where
  state : Engine
  main : Async.Value
  notices : List (List Async.Value)
  deriving Repr

def done (s : Engine) : Option Report := do
  let [(.done,out)] := s.queue | none
  let v := match out with
    | .fulfilled v | .rejected v => v
  return ⟨← {s with queue := []}.settle 3 returned,.promise 3,[[v]]⟩

def drive (time : Timing) (id : Nat) (passed : Bool) : Option Report := do
  let e ← startJobs time
  let e ← launch e id
  let e ← proceed time e passed
  done (← forward e)

def pauseQueue (t : Timing) : List (Reaction × Outcome) :=
  (if t.ready then [(.resume,inner)] else []) ++ [(.adopt,.fulfilled (.promise 4))]

structure Paused (time : Timing) (e s : Engine) : Prop where
  first : startJobs time = some e
  received : e.queue = [(.invoke,outer)]
  visible : DynamicNativePromise.Observed e 1
  launched : launch e 1 = some s
  order : s.queue = pauseQueue time
  nested : s.lookup 1 = some (if time.ready then .settled inner else .pending [.resume])
  chained : s.lookup 2 = some (.pending [.done])
  observer : s.lookup 3 = some (.pending [])
  callback : s.lookup 4 = some (.pending [])
  fresh : s.lookup 5 = none

theorem pause (t : Timing) : ∃ e s, Paused t e s := by
  cases t <;> refine ⟨_,_,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    exact DynamicNativePromise.available (p := _) rfl

structure Delivered (passed : Bool) (e : Engine) : Prop where
  enqueued : e.queue = [(.forward,result passed)]
  asyncResult : e.lookup 4 = some (.settled (result passed))
  adopted : e.lookup 5 = some (.pending [])
  imports : e.lookup 0 = some (.settled outer) ∧ e.lookup 1 = some (.settled inner)
  quiet : e.unhandled = []

theorem Paused.propagated {t e s} (h : Paused t e s) (passed : Bool) :
    ∃ u, proceed t s passed = some u ∧ Delivered passed u := by
  have ready := h.first
  have step := h.launched
  cases t <;> cases ready <;> cases step <;> cases passed <;>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩⟩

end JsProof.Test262.DynamicIndirect
