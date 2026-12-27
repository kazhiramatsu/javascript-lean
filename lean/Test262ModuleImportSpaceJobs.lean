import Test262ModuleImportSpaceRun

/-!
A single import reaction publishes the completed graph's namespace.
An async function subscribes its await continuation. A direct caller
subscribes its then handler. The result capability routes success or
the exact assertion failure to the two branches of $DONE.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleImportSpace
open Values

open Async (Outcome)
open ModuleDynamic (returned assertionFailed)

inductive Reaction where
  | publish
  | consume
  | resume
  | notify
  | forward
  deriving DecidableEq, Repr

abbrev Engine := Async.State Reaction

def observer : Frame → Reaction
  | .handler => .consume
  | .awaiting _ => .resume

def namespaceValue : Outcome := .fulfilled (.object 0)

def result (passed : Bool) : Outcome := if passed then returned else assertionFailed

-- No other jobs may be discarded while dispatching a reaction.
def dequeue (e : Engine) (op : Reaction) : Option (Outcome × Engine) := do
  let [(actual,outcome)] := e.queue | none
  guard (decide (actual = op))
  return (outcome,{e with queue := []})

def beginJobs (op : Reaction) : Option Engine := do
  let base : Engine := {}
  let s ← base.alloc.alloc.subscribe 0 .publish
  let s ← s.alloc.subscribe 1 op
  let s ← s.alloc.subscribe 2 .notify
  let s ← s.alloc.subscribe 3 .forward
  s.settle 0 returned

def reach (op : Reaction) : Option Engine := do
  let s ← beginJobs op
  let (done_,s) ← dequeue s .publish
  guard (decide (done_ = returned))
  let s ← s.settle 1 namespaceValue
  let (input,s) ← dequeue s op
  guard (decide (input = namespaceValue))
  return s

structure Report where
  notice : Outcome
  state : Engine
  deriving Repr

def report (s : Engine) (passed : Bool) : Option Report := do
  let s ← s.settle 2 (result passed)
  let (outcome,s) ← dequeue s .notify
  let s ← s.settle 3 returned
  let (v,s) ← dequeue s .forward
  guard (decide (v = returned))
  return ⟨outcome,← s.settle 4 v⟩

def settled (f : Frame) (b : Bool) : Option Report :=
  reach (observer f) >>= fun s => report s b

structure Protocol (b : Bool) (out : Report) : Prop where
  notified : out.notice = result b
  complete : out.state.queue = []
  quiet : out.state.unhandled = []
  importResult : out.state.lookup 1 = some (.settled namespaceValue)
  callback : out.state.lookup 2 = some (.settled (result b))
  finalValue : out.state.lookup 4 = some (.settled returned)

-- The two continuation forms have the same observable completion.
-- Even an assertion failure has a subscriber and is reported exactly
-- once. The trailing catch is then a fulfillment pass-through.
theorem protocol (f b) : ∃ out, settled f b = some out ∧ Protocol b out := by
  cases f <;> cases b <;> refine ⟨_,rfl,?_⟩ <;> constructor <;> rfl

theorem notified {f b out} (ok : settled f b = some out) : Protocol b out := by
  obtain ⟨v,h,p⟩ := protocol f b
  cases Option.some.inj (h.symm.trans ok)
  exact p

theorem consumed {s k v t} (ok : dequeue s k = some (v,t)) :
    s.queue = [(k,v)] ∧ t.queue = [] := by
  unfold dequeue at ok
  split at ok
  next op x found =>
    obtain ⟨_,same,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases ok
    cases of_decide_eq_true (ModuleTree.allowed same)
    exact ⟨found,rfl⟩
  next => contradiction

end JsProof.Test262.ModuleImportSpace
