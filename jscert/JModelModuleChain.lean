import JModelModuleRead
import JModelModuleChainJobs
import FlowModuleLiveFile
import Test262ModuleChain

/-!
An optional call on the promise or metadata can throw synchronously
while each issued import still resolves. Parse the caller with its
optional-chain grammar and check that no child statements were supplied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportRequests
open Test262 Test262.ModuleChain
open Test262.ModuleLiveComposition (Created Trace instantiate_iff trace_iff)
open Flow (Plan System Runs)
open Objects (Heap)
open Objects.CallSequence (dispatch dispatch_iff)

variable {W Q R : Type} {sys : System (Jobs.Queue × W) Q R}
  {calls : System (Heap Unit) Q R} {w : W} {name : String} {a : ModuleChain.Attempt}

def invoke (receiver : Nat) (property : Bool) :
    Plan (Heap Unit) Q R (Objects.Completion Objects.Value) :=
  .action (fun h => dispatch ops h (target receiver property) []) "invalid optional dispatch"

def Attempted (calls : System (Heap Unit) Q R) (name : String) (a : ModuleChain.Attempt) : Prop :=
  let (id,h) := frame name a.base
  Runs calls (invoke id a.property) h .typeError h

theorem attempted_iff : Attempted calls name a ↔ Throws name a := by
  unfold Attempted Throws
  cases frame name a.base
  exact Runs.action_iff.trans dispatch_iff

def Synchronous (calls : System (Heap Unit) Q R) (name : String) (cs : List ModuleChain.Attempt) :
    Prop :=
  (metadata name).2.heap.node (metadata name).1 = some {} ∧
  ModuleMeta.ensure (metadata name).2 name = metadata name ∧
  ∀ a ∈ cs, Attempted calls name a

theorem synchronous_iff {cs : List ModuleChain.Attempt} :
    Synchronous calls name cs ↔ Assertions name cs := by
  constructor
  · rintro ⟨proto,same,attempts⟩
    exact ⟨proto,same,fun c h => attempted_iff.mp (attempts c h)⟩
  · intro h
    exact ⟨h.nullPrototype,h.sameMeta,fun c mem => attempted_iff.mpr (h.failures c mem)⟩

def Client (sys : System (Jobs.Queue × W) Q R) (calls : System (Heap Unit) Q R)
    (w : W) (files : List Modules.File) : Prop :=
  ∃ f g cs s, files = [f,g] ∧
    Runs sys (decode Optional.lex (Read.calls 64) f.source) ({},w) cs ({},w) ∧
    ModuleSourceBinding.unique [f,g] = true ∧ (requests cs).isEmpty = false ∧
    (∀ requested ∈ requests cs, requested = g.name) ∧
    (∃ fuel, ModuleRead.scan fuel g.source = .ok []) ∧
    Modules.Links (db g.name) g.name .ready ∧
    ModuleNamespace.has (db g.name) g.name (.name "then") = some false ∧
    Created (db g.name) [] (graph g.name) s ∧ Trace (db g.name) s (graph g.name) s ∧
    Synchronous calls f.name cs ∧ Resolved sys w (requests cs).length

theorem file (sys : System (Jobs.Queue × W) Q R) (calls : System (Heap Unit) Q R) (w : W)
    {files : List Modules.File} : ModuleChain.Pass files ↔ Client sys calls w files := by
  constructor
  · rintro ⟨f,g,cs,s,order,h⟩
    obtain ⟨ts,lex,parsed⟩ := h.caller
    have child := h.input
    exact ⟨f,g,cs,s,order,decode_iff.mpr ⟨ts,lex,parsed,rfl⟩,
      child.unique,child.requested,child.exactNames,ModuleRead.scan_iff.mpr child.empty,
      child.linked,child.noThen,instantiate_iff.mpr h.created,trace_iff.mpr h.evaluated,
      synchronous_iff.mpr h.synchronous,resolved_iff.mpr h.asynchronous⟩
  · rintro ⟨f,g,cs,s,order,read,names,requested,targets,empty,link,noThen,beginRun,run,tests,jobs⟩
    obtain ⟨ts,lex,parsed,_⟩ := decode_iff.mp read
    exact ⟨f,g,cs,s,order,⟨ts,lex,parsed⟩,
      ⟨names,requested,targets,ModuleRead.scan_iff.mp empty,link,noThen⟩,
      instantiate_iff.mp beginRun,trace_iff.mp run,synchronous_iff.mp tests,resolved_iff.mp jobs⟩

end JsProof.JSCert.Registered.ImportRequests
