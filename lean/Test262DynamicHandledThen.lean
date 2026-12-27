import Test262DynamicActiveRequest
import Test262ModuleImportSpaceJobs

/-!
A native import promise with a synchronous assertion handler and two $DONE branches. Track the returned promise independently of the callback and its result. This projection assumes a completed JavaScript module without a callable then export.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicHandledThen
open DynamicActive (Tasks)
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

-- At each dequeue below there is exactly one pending listener. The
-- receiver of the first is the namespace and the second invokes $DONE.
def attach (s : Tasks) (id : Nat) : Option Tasks := do
  let e ← s.alloc.subscribe id ()
  e.alloc.subscribe s.fresh ()

def ready : Tasks := ({} : Tasks).alloc

structure Report where
  state : Tasks
  script : Async.Value
  notices : List (List Async.Value)
  deriving Repr

def receive (e : Tasks) (id : Nat) (passed : Bool) : Option Tasks := do
  let [((),.fulfilled (.object 0))] := e.queue | none
  {e with queue := []}.settle id (result passed)

def notify (e : Tasks) (id : Nat) : Option Report := do
  let [((),out)] := e.queue | none
  let v := match out with
    | .fulfilled v | .rejected v => v
  return ⟨← {e with queue := []}.settle id returned,.promise id,[[v]]⟩

def drive (s : Tasks) (id : Nat) (passed : Bool) : Option Report := do
  let e ← attach s id
  let e ← e.settle id namespaceValue
  let e ← receive e s.fresh passed
  notify e (s.fresh+1)

structure Observed (passed : Bool) (r : Report) : Prop where
  execution : ∃ a b c, attach ready 0 = some a ∧
    a.lookup 0 = some (.pending [()]) ∧ a.lookup 1 = some (.pending [()]) ∧
    a.lookup 2 = some (.pending []) ∧ a.queue = [] ∧
    a.settle 0 namespaceValue = some b ∧ b.queue = [((),namespaceValue)] ∧
    receive b 1 passed = some c ∧ c.queue = [((),result passed)] ∧ notify c 2 = some r
  script : r.script = .promise 2
  done : r.notices = [[if passed then .scalar .undef else .testError 0]]
  namespaceObject : r.state.lookup 0 = some (.settled namespaceValue)
  handler : r.state.lookup 1 = some (.settled (result passed))
  last : r.state.lookup 2 = some (.settled returned)
  quiet : r.state.unhandled = [] ∧ r.state.queue = []

theorem run (passed : Bool) : ∃ r, drive ready 0 passed = some r ∧ Observed passed r := by
  cases passed <;> exact ⟨_,rfl,⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem failed : ∃ r, drive ready 0 false = some r ∧
    r.notices = [[.testError 0]] ∧ r.state.lookup 2 = some (.settled returned) ∧
    r.state.unhandled = [] := by
  obtain ⟨r,step,h⟩ := run false
  exact ⟨r,step,h.done,h.last,h.quiet.1⟩

end JsProof.Test262.DynamicHandledThen
