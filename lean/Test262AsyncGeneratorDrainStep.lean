import Test262AsyncGeneratorDrainProof
import Test262AsyncEdgeComplete

/-!
The boundary exposes a call, the end of synchronous PromiseResolve,
and later delivery of the reaction as different events. During a
native promise's constructor lookup or thenable getter the caller may
submit further requests. Only a return at the head can be resumed.
The promise argument and the subscribed promise need not be the same.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Record ended)

structure State where
  queue : Queue := .idle
  subscribed : Option Nat := none
  deriving Repr

inductive Input where
  | call (request : Request)
  | abrupt (id : Nat) (error : Async.Value)
  | register (id promise : Nat)
  | resume (id promise : Nat) (outcome : Outcome)
  deriving Repr

/-- The code supplying events performs PromiseResolve and may submit
further calls before reporting its normal or abrupt completion. -/
def State.resolve : State → Option (Nat × Async.Value)
  | ⟨.waiting i v _ _,none⟩ => some (i,v)
  | _ => none

def result : Outcome → Response
  | .fulfilled v => .item v true
  | .rejected e => .reject e

def runDrain (front rear : List Request) (acc : List Record) : State × List Record :=
  let (q,rs) := drain front rear acc
  (⟨q,none⟩,rs)

def step (s : State) (event : Input) : Option (State × List Record) := do
  match s.queue,event with
  | .idle,.call r => return runDrain [r] [] []
  | .waiting i v front rear,.call r =>
    return (⟨.waiting i v front (r :: rear),s.subscribed⟩,[])
  | .waiting i _ front rear,.abrupt j e =>
    guard (j = i ∧ s.subscribed = none)
    return runDrain front rear [(i,.reject e)]
  | .waiting i _ _ _,.register j p =>
    guard (j = i ∧ s.subscribed = none)
    return ({s with subscribed := some p},[])
  | .waiting i _ front rear,.resume j p r =>
    guard (j = i ∧ s.subscribed = some p)
    return runDrain front rear [(i,result r)]
  | .idle,_ => none

structure View where
  pending : List Request
  subscribed : Option Nat

def State.view (s : State) : View := ⟨s.queue.contents,s.subscribed⟩

inductive Turn : View → Input → View → List Record → Prop
  | idle {r out tail} : Drain [r] out tail →
      Turn ⟨[],none⟩ (.call r) ⟨tail,none⟩ out
  | queue {i v rest active r} :
      Turn ⟨.leave i v :: rest,active⟩ (.call r) ⟨.leave i v :: (rest ++ [r]),active⟩ []
  | abrupt {i v rest e out tail} : Drain rest out tail →
      Turn ⟨.leave i v :: rest,none⟩ (.abrupt i e) ⟨tail,none⟩ ((i,.reject e) :: out)
  | subscribe {i v rest p} :
      Turn ⟨.leave i v :: rest,none⟩ (.register i p) ⟨.leave i v :: rest,some p⟩ []
  | resume {i v rest p r out tail} : Drain rest out tail →
      Turn ⟨.leave i v :: rest,some p⟩ (.resume i p r) ⟨tail,none⟩ ((i,result r) :: out)

/-- The only invalid representation would subscribe an idle generator. -/
def State.Valid (s : State) := s.queue = .idle → s.subscribed = none

theorem runDrain_spec {front rear acc t rs} (h : runDrain front rear acc = (t,rs)) :
    t.subscribed = none ∧ ∃ out, rs = acc.reverse ++ out ∧ Drain (front ++ rear.reverse) out t.queue.contents := by
  obtain ⟨q,xs,eq⟩ := view (drain front rear acc)
  rw [runDrain,eq] at h
  cases h
  exact ⟨rfl,drained eq⟩

end JsProof.Test262.AsyncGeneratorDrain
