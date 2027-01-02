import FlowAggregateTargetSetup
import FlowClassLineage

/-!
On the supported pristine empty array no callback can observe the
intermediate descriptor images. The error allocation therefore uses
the final descriptor pointing at the next fresh array, exactly as in
the existing constructor. The live proxy query remains a separate step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AggregateTargetComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key Outcome)
open Values (Text)
open ErrorTextComposition (Operation)
open Flow.ObjectEffect (next)
open ErrorRender (text noGetters)
open ErrorIdentity (seed Ready Target prototypeKey)
open ErrorBrandComposition (place place_iff)
open ErrorRenderComposition (normal normal_iff)
open AggregateFields (Store Message V ctor empty)
open AggregateTarget (Sites start target sites input custom post newId choose)
open GlobalVisibility (varKey)
variable {h t : Store} {i j : ObjectId} {v : V} {x : Option Nat}
  {vs ws : List V} {n expected : Nat}

open AggregateTarget (World Constructed)
open Flow.PrototypeGraph (direct direct_effect)

def request (s : Sites) (v : V) : Code Store V :=
  normal (get (s.hooks v) noGetters s.proxy prototypeKey (.object s.proxy))

theorem request_trace {s : Sites} (seen : AggregateTarget.Read h s v) :
    Trace (request s v) h v h := by
  rw [request,normal_iff,Trace,trace_iff,get_eq]
  exact seen.result

def allocate (array proto : ObjectId) : Code Store ObjectId :=
  .read fun w => require (w.node array = some empty) <|
    (place true (ErrorIdentity.finalObject proto (w.nodes.length + 1) .aggregate)).bind fun id =>
    (place false empty).bind fun _ => .done id

theorem allocated (arg : h.node i = some empty) (v : V) :
    Trace (allocate i (choose v)) h h.nodes.length (AggregateTarget.output h v) := by
  rw [Trace,Flow.VM.execution_iff,allocate,Flow.Runs.read_iff,require_iff]
  exact ⟨arg,Flow.VM.execution_iff.mp (bind_iff.mpr ⟨_,_,place_iff.mpr rfl,
    bind_iff.mpr ⟨_,_,place_iff.mpr rfl,done_iff.mpr ⟨rfl,rfl⟩⟩⟩)⟩

def construct (x : Option Nat) (v : V) : Code Store ObjectId :=
  (setup x).bind fun args =>
  (request args.1 v).bind fun value =>
  (select value).bind (allocate args.2)

theorem constructed (ok : Constructed h x v) :
    Trace (construct x v) h (newId h) (post h v) :=
  bind_iff.mpr ⟨_,_,prepared ..,bind_iff.mpr ⟨_,_,request_trace ok.read,
    bind_iff.mpr ⟨_,_,trace_iff.mpr (select_eq ..),allocated ok.setup.array v⟩⟩⟩

theorem construct_iff (ok : World h x) :
    Trace (construct x v) h i t ↔ i = newId h ∧ t = post h v := by
  have ran := constructed (AggregateTarget.construct ok v)
  exact ⟨fun path => unique path ran,by rintro ⟨rfl,rfl⟩; exact ran⟩

theorem parent_iff : Trace (direct i) h (.normal v) t ↔
    Objects.Lineage.direct h i = some (.normal v,t) := by
  rw [Trace,trace_iff,direct_effect]

theorem constructed_parent (ok : World h x) (path : Trace (construct x v) h i t) :
    Trace (direct i) t (.normal (.object (choose v))) t ∧
    World t x ∧ ErrorCause.Extension h t := by
  obtain ⟨rfl,rfl⟩ := (construct_iff ok).mp path
  have result := AggregateTarget.construct ok v
  exact ⟨parent_iff.mpr result.result.prototype,result.world,result.kept⟩

end JsProof.Test262.AggregateTargetComposition
