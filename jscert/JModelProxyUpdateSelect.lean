import JModelProxyMutationSteps
import Test262ProxyUpdateCheck

/-! The define handler in the logging case has a different identity
from the descriptor handler. Choosing a sibling changes the starting
object and links, without replacing the allocated receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyChange
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId)
open Test262.ProxyQuery (setterId)
open Test262.ProxyUpdate (Section Model Memory Origin Observation Action View view ops Step)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {w : View} {k : Key} {v : V}
  {o : Origin} {a : Action} {want : Observation} {xs ys : List Action}
open Test262.ProxyUpdate (Assigned)
open ProxyCommit (EndpointAt write write_iff commit written)

def methods : Methods Memory :=
  ⟨named "getOwnPropertyDescriptor",
    ProxyTransit.selector inert (fun _ f => decide (f = setterId)) (key "defineProperty"),
    named "set",named "deleteProperty"⟩

theorem implements (model path) : Models methods (ops model path) := by
  exact ⟨ProxyTransit.names _,ProxyTransit.selects _ _ _,ProxyTransit.names _,ProxyTransit.names _⟩

theorem picked (s : Section) (h o) : Models methods (view s h o).api := by
  cases o with
  | direct | child => exact implements s.model Test262.ProxyForward.links
  | siblingChild => exact implements s.model Test262.ProxyQuery.sibling

def perform (w : View) (k : Key) (v : V) (want : Observation) : Command Memory :=
  expect (write w.api methods 3 3 w.self k v w.base) (fun b => decide (b = want.status))

def Arrived (w : View) (k : Key) (v : V) (want : Observation) (t : Heap Memory) :=
  EndpointAt w.api.links (w.api.select .write) methods.write
    (commit w.api methods 3 w.self k v) (written w.api w.self k v)
    3 w.base w.h want.status t

theorem arrived (ok : Models methods w.api) :
    Runs machine (perform w k v want) w.h () t ↔ Arrived w k v want t :=
  ProxyCommit.bool.trans (ProxyCommit.endpoint ok.write).symm

theorem performed (ok : Models methods w.api) :
    Runs machine (perform w k v want) w.h () t ↔ Assigned w k v want t := by
  rw [perform,ProxyCommit.bool,write_iff ok]
  dsimp only
  rw [Objects.Proxies.Forward.Mutations.write_iff]
  unfold Assigned
  exact ⟨fun run => ⟨run,by cases want <;> rfl⟩,fun ok => ok.1⟩

def assign (s : Section) (o : Origin) (k : Key) (v : V) (want : Observation) : Command Memory :=
  .read fun h => let r := view s h o
                 .write r.h (perform r k v want)

theorem assigns :
    Runs machine (assign s o k v want) h () t ↔ Assigned (view s h o) k v want t := by
  rw [assign,Runs.read_iff,Runs.write_iff]
  exact performed (picked s h o)

end JsProof.JSCert.Registered.ProxyChange
