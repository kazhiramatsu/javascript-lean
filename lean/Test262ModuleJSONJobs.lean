import Test262ModuleJSONExecution
import Test262ModuleImportSpaceJobs

/-!
One dynamic re-import of an already evaluated JSON module.
Publication, the user's handler and the two-branch $DONE subscription
are distinct FIFO reactions. No extra catch is inserted. Only a
non-thenable namespace can reach this path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects
open ModuleImportSpace (Engine Report dequeue result namespaceValue)
open ModuleDynamic (returned)
open ModuleTree (allowed)

-- 0 is the evaluation result, 1 the import capability, 2 the handler
-- result and 3 the terminal then. All four are distinct.
def reach : Option Engine := do
  let empty : Engine := {}
  let s ← empty.alloc.alloc.subscribe 0 .publish
  let s ← s.alloc.subscribe 1 .consume
  let s ← s.alloc.subscribe 2 .notify
  let s ← s.settle 0 returned
  let (evaluation,s) ← dequeue s .publish
  guard (decide (evaluation = returned))
  let s ← s.settle 1 namespaceValue
  let (input,s) ← dequeue s .consume
  guard (decide (input = namespaceValue))
  return s

def notify (s : Engine) (pass : Bool) : Option Report := do
  let s ← s.settle 2 (result pass)
  let (reply,s) ← dequeue s .notify
  return ⟨reply,← s.settle 3 returned⟩

structure Reported (pass : Bool) (out : Report) : Prop where
  notice : out.notice = result pass
  completed : out.state.queue = []
  quiet : out.state.unhandled = []
  evaluation : out.state.lookup 0 = some (.settled returned)
  namespaceSent : out.state.lookup 1 = some (.settled namespaceValue)
  reaction : out.state.lookup 2 = some (.settled (result pass))
  terminal : out.state.lookup 3 = some (.settled returned)

def settled (pass : Bool) := reach >>= fun s => notify s pass

theorem reported (pass) : ∃ out, settled pass = some out ∧ Reported pass out := by
  cases pass <;> exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

structure Result where
  passed : Bool
  after : World
  receipt : Option Report
  deriving Repr

def asyncRun (g : Graph) (f : Handler) (s : World) : Option Result := do
  let t ← execute ⟨g,g.root,none⟩ s g.root.steps
  guard (decide (ModuleNamespace.has g.db f.target (.name "then") = some false))
  let _ ← g.value f.target
  let active ← reach
  let (b,last) ← finalStep ⟨g,g.root,some f⟩ t f.body
  let receipt ← notify active b
  return ⟨b,last,some receipt⟩

structure Delivered (g : Graph) (f : Handler) (s : World) (r : Result) : Prop where
  noThen : ModuleNamespace.has g.db f.target (.name "then") = some false
  reused : ∃ v, g.value f.target = some v ∧ cached f.target g.loaded.cache = some v
  assertion : ∃ t, Runs ⟨g,g.root,none⟩ s g.root.steps t ∧ f.body.observation = true ∧
    action ⟨g,g.root,some f⟩ t f.body = some (r.passed,r.after)
  notified : ∃ out, r.receipt = some out ∧ settled r.passed = some out ∧ Reported r.passed out

theorem delivered {g f s r} (ok : asyncRun g f s = some r) : Delivered g f s r := by
  unfold asyncRun at ok
  obtain ⟨t,prior,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,noThen,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,reused,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨active,scheduled,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨b,after⟩,last,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨receipt,notified,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  unfold finalStep at last
  obtain ⟨_,check_,ran⟩ := Assign.bind_some_iff.mp last
  have done_ : settled b = some receipt := by
    unfold settled
    rw [scheduled]
    exact notified
  obtain ⟨out,got,facts⟩ := reported b
  cases Option.some.inj (got.symm.trans done_)
  exact ⟨of_decide_eq_true (allowed noThen),⟨v,reused,(cache_hit reused).2⟩,
    ⟨t,run_iff.mp prior,allowed check_,ran⟩,⟨_,rfl,got,facts⟩⟩

end JsProof.Test262.ModuleJSON
