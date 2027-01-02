import JModelAssignSelect

/-! Snapshot the target after the descriptor trap, then run a delayed
conversion. The check must use that snapshot even when conversion has
changed the target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyTransfer
open Objects (ObjectId Key Descriptor Heap Object Outcome)
open Objects.Proxies (Link Method Report Hooks)
open Flow (Runs)
open Flow.Linear (effect machine runs_iff effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain)
open Flow.ProxyEffect (dispatch dispatch_iff)
variable {S A B : Type} {ops : Hooks S} {call : Objects.Calls S}
variable {m : Port S}
open Objects.Proxies (checked honorsKeys honorsOwn honorsWrite)

abbrev Fields := Option Descriptor

def guardReport (o : Object) (k : Key) (d : Fields) : Code S Fields :=
  if honorsOwn o k d then .done (.normal d) else .done .typeError

theorem guard_iff (o : Object) (k : Key) (d : Fields) :
    Implements machine (guardReport o k d) (fun h : Heap S => checked (honorsOwn o k d) h d) := by
  intro h out t
  rw [runs_iff]
  dsimp only [guardReport,checked]
  cases honorsOwn o k d <;> rfl

def finish (m : Port S) (k : Key) (o : Object) : Report → Code S Fields
  | .invalid => .done .typeError
  | .missing => guardReport o k none
  | .full d => guardReport o k (some d)
  | .delayed id => next (m.complete id) fun d => guardReport o k (some d)

theorem finish_iff (ok : Models m ops call) (k o r) :
    Implements machine (finish m k o r) (fun h => Objects.Proxies.finishReport ops k o h r) := by
  cases r with
  | invalid => exact Implements.done _
  | missing => exact guard_iff o k none
  | full d => exact guard_iff o k (some d)
  | delayed id =>
    exact chain (ok.complete id)
      (g := fun d h => checked (honorsOwn o k (some d)) h (some d))
      (fun d => guard_iff o k (some d))

def snapshot (m : Port S) (target : ObjectId) (k : Key) (r : Report) : Code S Fields :=
  .read fun h => Flow.Linear.fetch (h.node target) fun o => finish m k o r

theorem snapshot_iff (ok : Models m ops call) (target k r) :
    Implements machine (snapshot m target k r) (fun h => do
      let o ← h.node target
      Objects.Proxies.finishReport ops k o h r) := by
  intro h out t
  dsimp only [snapshot]
  rw [Runs.read_iff]
  cases h.node target with
  | none => exact Implements.blocked _
  | some o => exact finish_iff ok k o r

theorem delayed {h t : Heap S} {id target k o d}
    (node : h.node target = some o)
    (converted : Runs machine (m.complete id) h (.normal d) t) :
    Runs machine (snapshot m target k (.delayed id)) h
      (if honorsOwn o k (some d) then .normal (some d) else .typeError) t := by
  rw [snapshot,Runs.read_iff,node]
  apply Runs.bind_iff.mpr
  refine ⟨_,_,converted,?_⟩
  change Runs _ (guardReport o k (some d)) _ _ _
  rw [guardReport]
  cases honorsOwn o k (some d) <;> exact .done

end JsProof.JSCert.Registered.ProxyTransfer
