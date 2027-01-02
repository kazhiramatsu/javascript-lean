import JModelLegacyStops

/-!
The method first boxes its receiver. An invalid accessor stops before
property-key coercion. A successful key conversion can change both the
prototype path and the number of nodes used as the profile's bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Accessors
open Objects (Heap ObjectId Key Descriptor Outcome)
open Objects.Legacy (Operations Method Action Side)
open Flow (Plan Runs System)
open Flow.ObjectEffect (Code next chain lift atomic)
open Flow.Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Operations S} {h t : Heap S} {out : Objects.Completion Objects.Value}
variable {p : Parts S Q R} {side : Side} {i n : Nat} {k : Key}

variable {act : Action} {method : Method} {receiver property arg : Objects.Value}

def perform (p : Parts S Q R) (i : ObjectId) (k : Key) :
    Action → Code S Q R Objects.Value
  | .lookup side => .read fun h => search p side k h.nodes.length i
  | .define side f => (p.define i k (side.fields f)).bind fun r =>
    .read fun h => .write h (.done (r.map fun _ => .undef))

theorem performs (ok : Matches sys ops p) :
    Implements sys (perform p i k act) (fun h => Objects.Legacy.apply ops h i k act) := by
  cases act with
  | lookup side =>
    intro h r t
    rw [perform,Runs.read_iff,searches ok]
    exact Iff.rfl
  | define side f =>
    exact Flow.ObjectEffect.map (ok.define i k (side.fields f))
      (Objects.Outcome.map fun _ => Objects.Value.undef)

def dispatch (ops : Operations S) (p : Parts S Q R) (method : Method)
    (receiver property arg : Objects.Value) : Code S Q R Objects.Value :=
  next (p.box receiver) fun i =>
    .read fun h =>
      match Objects.Legacy.authorize ops h arg method with
      | none => .done .typeError
      | some action => next (p.key property) fun k => perform p i k action

theorem dispatches (ok : Matches sys ops p) :
    Implements sys (dispatch ops p method receiver property arg)
      (fun h => Objects.Legacy.run ops h method receiver property arg) := by
  unfold dispatch Objects.Legacy.run
  apply chain (ok.box receiver)
  intro target s r u
  rw [Runs.read_iff]
  dsimp only
  cases Objects.Legacy.authorize ops s arg method with
  | none => exact Implements.done _
  | some action =>
    exact chain (ok.key property) (fun k => performs (i := target) (k := k) (act := action) ok)

theorem dispatched (ok : Matches sys ops p) :
    Runs sys (dispatch ops p method receiver property arg) h out t ↔
      Objects.Legacy.Executes ops h method receiver property arg (out,t) :=
  (dispatches ok).trans Objects.Legacy.run_iff

end JsProof.JSCert.Registered.Accessors
