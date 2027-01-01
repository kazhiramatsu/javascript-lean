import ObjectProxyDispatch
import FlowObjectEffect

/-!
Transfer proxy dispatch into Flow. Snapshot the handler and target, then
run the lookup exactly once. A missing trap forwards in the resulting
state. The ordinary target restriction is the one in ObjectProxyDispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyEffect
open Objects Proxies
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R A : Type} {sys : System (Objects.Heap S) Q R}

def dispatch (link : Heap S → ObjectId → Link) (base : ObjectId)
    (lookup : ObjectId → Code S Q R (Option ObjectId))
    (direct : ObjectId → Code S Q R A)
    (trap : ObjectId → ObjectId → ObjectId → Code S Q R A) : Code S Q R A :=
  .read fun h =>
  match link h base with
  | .ordinary => direct base
  | .revoked => .done .typeError
  | .live target handler =>
    match link h target with
    | .ordinary => ObjectEffect.next (lookup handler) fun
      | none => direct target
      | some fid => trap fid handler target
    | _ => .blocked "proxy target is not ordinary"

theorem dispatch_iff (ops : Hooks S) (op : Method) (base : ObjectId)
    {lookup : ObjectId → Code S Q R (Option ObjectId)}
    {direct : ObjectId → Code S Q R A}
    {trap : ObjectId → ObjectId → ObjectId → Code S Q R A}
    {ordinary : Direct S A} {trapped : Trapped S A}
    (select : ∀ id, Implements sys (lookup id) (fun h => some (ops.lookup h id op)))
    (forward : ∀ i, Implements sys (direct i) (fun h => ordinary h i))
    (invoke : ∀ f id target, Implements sys (trap f id target)
      (fun h => trapped h f id target)) :
    Implements sys (dispatch ops.link base lookup direct trap)
      (fun h => Proxies.dispatch ops op ordinary trapped h base) := by
  intro h out t
  dsimp only [dispatch,Proxies.dispatch]
  rw [Runs.read_iff]
  cases ops.link h base with
  | ordinary => exact forward _
  | revoked => exact Implements.done _
  | live target handler =>
    dsimp only
    cases ops.link h target with
    | ordinary =>
      exact @ObjectEffect.chain S Q R (Option ObjectId) A sys
        _ (fun | none => direct target | some fid => trap fid handler target) _
        (fun chosen s => match chosen with
          | none => ordinary s target
          | some f => trapped s f handler target)
        (select handler) (fun | none => forward target | some f => invoke f handler target) h out t
    | _ => exact Implements.blocked _

end JsProof.Flow.ProxyEffect
