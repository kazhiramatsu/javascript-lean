import Test262DynamicMetaReject
import Test262ModuleDynamicJobs

/-!
The rejection is initially unhandled. Promise.resolve verifies the native promise identity without attaching a handler. The conditional then installs catch and the two final callbacks. The recovery job reads the original exception's inherited constructor before any success notification.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicMeta
open DynamicActive.Intrinsic (key read)
open ModuleDynamic (returned)
open Objects.Assign (bind_some_iff)

def attach (tasks : Pool) : Option Pool := do
  let e ← tasks.alloc.subscribe 0 .recover
  e.alloc.subscribe 1 .notify

-- Only the default-host arm is admitted. A host that added a conversion
-- property would enter the source's alternate branch. Nothing here
-- assumes that branch has a handled import.
def beginScript (owner : String) : Option Pending := do
  let step ← issue owner
  let 0 ← DynamicNativePromise.resolve step.tasks 0 | none
  guard (← condition step.store owner)
  return {step with tasks := ← attach step.tasks}

def listening : Pool :=
  {fresh := 3,table := [(1,.pending [.notify]),(2,.pending []),(1,.pending [])] ++
    rejected.table,queue := [(.recover,failure 14)]}

theorem listened (owner : String) :
    beginScript owner = some ⟨failed owner,listening⟩ := by
  unfold beginScript
  refine bind_some_iff.mpr ⟨_,(created owner).reply,?_⟩
  refine bind_some_iff.mpr ⟨0,(created owner).intrinsic.reuses,?_⟩
  exact bind_some_iff.mpr ⟨true,selected owner,rfl⟩

def recover (s : Pending) : Option Pool := do
  let [(.recover,.rejected (.object id))] := s.tasks.queue | none
  let (.normal (.object 11),_) ← read s.store.heap id (key "constructor") | none
  {s.tasks with queue := []}.settle 1 returned

def recovered : Pool :=
  {listening with
    table := (1,.settled returned)::listening.table,
    queue := [(.notify,returned)]}

structure Report where
  calls : List (List Async.Value)
  tasks : Pool
  deriving Repr

def announce (s : Pool) : Option Report := do
  let [(.notify,reply)] := s.queue | none
  let arg := match reply with
    | .fulfilled v | .rejected v => v
  let t ← {s with queue := []}.settle 2 returned
  pure ⟨[[arg]],t⟩

def finalReport : Report :=
  ⟨[[.scalar .undef]],{recovered with
    table := (2,.settled returned)::recovered.table,
    queue := []}⟩

def drive (s : Pending) := recover s >>= announce

structure Handled (owner : String) : Prop where
  creation : Created owner
  identity : DynamicNativePromise.resolve rejected 0 = some 0
  arm : condition (failed owner) owner = some true
  sync : beginScript owner = some ⟨failed owner,listening⟩
  listener : attach rejected = some listening
  cleared : listening.unhandled = []
  waiting : listening.lookup 1 = some (.pending [.notify])
  queued : listening.queue = [(.recover,failure 14)]
  caught : recover ⟨failed owner,listening⟩ = some recovered
  action : recovered.queue = [(.notify,returned)]
  notify : announce recovered = some finalReport
  driver : drive ⟨failed owner,listening⟩ = some finalReport
  original : finalReport.tasks.lookup 0 = some (.settled (failure 14))
  chained : finalReport.tasks.lookup 1 = some (.settled returned)
  last : finalReport.tasks.lookup 2 = some (.settled returned)
  calls : finalReport.calls = [[.scalar .undef]]
  quiet : finalReport.tasks.unhandled = [] ∧ finalReport.tasks.queue = []

theorem handled (owner : String) : Handled owner :=
  ⟨created owner,(created owner).intrinsic.reuses,selected _,listened _,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem no_pending (owner : String) {s : Pending} (ok : beginScript owner = some s) :
    s.tasks.unhandled = [] ∧ s.tasks.queue = [(.recover,failure 14)] ∧
    drive s = some finalReport ∧ finalReport.tasks.unhandled = [] := by
  have eq := Option.some.inj (ok.symm.trans (listened owner))
  subst s
  have h := handled owner
  exact ⟨h.cleared,h.queued,h.driver,h.quiet.1⟩

end JsProof.Test262.DynamicMeta
