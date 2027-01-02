import JModelAssignReceiver
import JModelProxyMutationStages
import FlowClassIntegrityRun
import ObjectIntegrityProxy

/-! Integrity methods on the ordinary fallback target. A missing
object blocks a request and a failed property update retains the
original store and returns false. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}

def snapshot (i : ObjectId) (f : Object → A) : Code S A :=
  ProxyTransfer.fetch i f

theorem snapshot_iff (i : ObjectId) (f : Object → A) :
    Implements machine (snapshot i f) (fun h : Heap S => do
      let o ← h.node i
      return (.normal (f o),h)) := by
  intro h c t
  rw [snapshot,ProxyTransfer.fetch_iff]
  dsimp only
  cases h.node i <;> rfl

def modify (i : ObjectId) (edit : Object → Option Object) : Code S Bool :=
  .read fun h => Flow.Linear.fetch (h.node i) fun o =>
    match edit o with
    | none => .done (.normal false)
    | some updated => .write (h.setNode i updated) (.done (.normal true))

def direct : Flow.Integrity.Methods S Empty Empty where
  prevent i := modify i (fun o => some (Objects.Integrity.close o))
  extensible i := snapshot i Object.extensible
  keys i := snapshot i Object.ownKeys
  own i k := snapshot i (fun o => o.own k)
  define i k f := modify i (fun o => Objects.Properties.define o k f)

theorem defined (i k f) : Implements machine (direct.define i k f)
    (fun h : Heap S => ordinary.define h i k f) := by
  intro h c t
  rw [runs_iff]
  dsimp only [direct,modify,effect,ordinary]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Flow.Linear.fetch,Option.bind_eq_bind,Option.bind_some]
    cases Objects.Properties.define o k f <;> rfl

theorem plain : Flow.Integrity.Models machine (direct (S:=S)) ordinary := by
  constructor
  · intro i h c t
    rw [runs_iff]
    dsimp only [direct,modify,effect,ordinary]
    cases h.node i <;> rfl
  · exact fun i => snapshot_iff i Object.extensible
  · exact fun i => snapshot_iff i Object.ownKeys
  · exact fun i k => snapshot_iff i (fun o => o.own k)
  · exact defined

end JsProof.JSCert.Registered.ProxyKeySequence
