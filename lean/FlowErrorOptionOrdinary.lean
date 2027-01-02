import FlowErrorOptionInstall

/-!
Ordinary cause installation walks the prototype chain for presence
without invoking a getter. If present, Get starts again from the
options object with that object as receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorCauseComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorTextComposition (Operation)
open ErrorCause (V Access causeKey hidden)
open Objects (Heap ObjectId Key)
open Flow.ObjectEffect (next)
open Values (Text)
variable {S : Type} {h t : Heap S} {i j : ObjectId} {v : V} {k : Key}

def has (i : ObjectId) (k : Key) : Operation S Bool := .read fun w =>
  (Flow.OrdinaryAccess.lookup i k w.nodes.length).bind fun hit => .done (.normal hit.isSome)

theorem has_eq (i : ObjectId) (k : Key) (w : Heap S) :
    effect (has i k) w = Objects.Proxies.Presence.direct w i k := by
  rw [has,effect,sequence,implementation_eq (Flow.OrdinaryAccess.lookup_iff ..),
    Objects.Proxies.Presence.direct]
  cases Objects.search w i k w.nodes.length <;> rfl

def ordinary (call : Objects.Calls S) : Ports S where
  has := has
  get i k := .read fun w => AnnexIteration.read call i k (.object i) w.nodes.length

theorem modeled (call : Objects.Calls S) :
    Models (ordinary call) (ErrorCause.ordinary call) where
  has := has_eq
  get i k w := AnnexIteration.read_eq call i k (.object i) w.nodes.length w

end JsProof.Test262.ErrorCauseComposition
