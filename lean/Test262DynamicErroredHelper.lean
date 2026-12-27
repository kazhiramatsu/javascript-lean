import Test262DynamicErroredError
import Test262ModuleDynamicJobs

/-!
Model the pinned asyncHelpers.js assert.throwsAsync path with a native import promise. The helper forwards fulfillment or rejection through resSettlementP, checks the thrown constructor and adopts the resulting promise. An adoption job is separate from the reaction that settles the outer assertion. Both orders of publication relative to that job are permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Async (Outcome)
open ModuleDynamic (returned assertionFailed)

inductive Handler where
  | adopt | forward | checkError | settleAssertion | resume
  deriving Repr, DecidableEq

abbrev Engine := Async.State Handler

-- 0 is the helper's result, 1 the import, 2 resSettlementP, 3 the
-- ignored response of res.then, 4 the checked chain. The adoption job
-- installs the remaining reaction and allocates ignored result 5.
def start : Option Engine := do
  let e : Engine := {}
  let e ← e.alloc.alloc.alloc.alloc.subscribe 1 .forward
  let e ← e.alloc.subscribe 2 .checkError
  let e := {e with queue := e.queue ++ [(Handler.adopt,Outcome.fulfilled (.promise 4))]}
  e.subscribe 0 .resume

def adopt (s : Engine) : Option Engine := do
  let (.adopt,.fulfilled (.promise 4)) :: jobs := s.queue | none
  {s with queue := jobs}.alloc.subscribe 4 .settleAssertion

def launch (early : Bool) (r : Outcome) : Option Engine := do
  let e ← start
  if early then adopt (← e.settle 1 r)
  else (← adopt e).settle 1 r

def forward (s : Engine) : Option Engine := do
  let [(.forward,v)] := s.queue | none
  let e ← {s with queue := []}.settle 2 v
  e.settle 3 returned

def predicate (h : Heap) (s : Engine) : Option Engine := do
  let [(.checkError,r)] := s.queue | none
  {s with queue := []}.settle 4 (if accepts h r then returned else assertionFailed)

def complete (s : Engine) : Option Engine := do
  let [(.settleAssertion,v)] := s.queue | none
  let e ← {s with queue := []}.settle 0 v
  e.settle 5 returned

structure Report where
  answer : Outcome
  state : Engine
  deriving Repr

def resume (s : Engine) : Option Report := do
  let [(.resume,r)] := s.queue | none
  return ⟨r,{s with queue := []}⟩

def prepare (early : Bool) (r : Outcome) : Option Engine := launch early r >>= forward

def captured (early : Bool) (v : Async.Value) : Engine :=
  (prepare early (.rejected v)).getD {}

theorem prepared (early : Bool) (v : Async.Value) :
    prepare early (.rejected v) = some (captured early v) ∧
      (captured early v).queue = [(.checkError,.rejected v)] := by
  cases early <;> exact ⟨rfl,rfl⟩

def throwsAsync (h : Heap) (early : Bool) (r : Outcome) : Option Report := do
  guard (validPromise h)
  let captured ← prepare early r
  let verdict ← predicate h captured
  resume (← complete verdict)

structure Observed (r expected : Outcome) (out : Report) : Prop where
  reply : out.answer = expected
  finalResult : out.state.lookup 0 = some (.settled expected)
  argument : out.state.lookup 1 = some (.settled r)
  wrapped : out.state.lookup 2 = some (.settled r)
  forwarded : out.state.lookup 3 = some (.settled returned)
  checked : out.state.lookup 4 = some (.settled expected)
  adopted : out.state.lookup 5 = some (.settled returned)
  empty : out.state.queue = []
  clean : out.state.unhandled = []

theorem assertion (h : Heap) (valid : validPromise h = true)
    (early : Bool) (v : Async.Value) :
    ∃ r, throwsAsync h early (.rejected v) = some r ∧
      Observed (.rejected v) (if accepts h (.rejected v) then returned else assertionFailed) r := by
  have ready := prepared early v
  have inspected : predicate h (captured early v) =
      {(captured early v) with queue := []}.settle 4
        (if accepts h (.rejected v) then returned else assertionFailed) := by
    rw [predicate,ready.2]
  unfold throwsAsync
  rw [valid,ready.1,show (guard (f := Option) (true = true)) = some () from rfl,
    Option.bind_eq_bind,Option.bind_some]
  rw [Option.bind_eq_bind,Option.bind_some,inspected]
  cases verdict : accepts h (.rejected v) <;> cases early <;>
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end JsProof.Test262.DynamicErrored
