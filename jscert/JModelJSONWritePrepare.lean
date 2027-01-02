import JModelJSONEffect
import ObjectJSONWriteMachine

/-!
Property preparation for stringify. Resolve the value from the live
holder before the toJSON lookup. Its possible call uses that value as
receiver. The replacer instead receives the holder and the hook result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONWritePrepare
open Objects
open JSONWrite (Ops Prepared)
open Values (Text)
open JSONEffect (lift lifted followed chain)
open Flow.Linear (effect)
variable {S : Type} (ops : Ops S)

def hook (k : Text) (v : Objects.Value) : JSONEffect.Op S Objects.Value :=
  if JSONWrite.possibleHook v then
    JSONEffect.proceed (lift fun h => ops.getV h v JSONWrite.field) fun
      | .object id =>
        if ops.callable id then lift fun h => ops.call h id v [.primitive (.text k)]
        else .done (.normal v)
      | _ => .done (.normal v)
  else .done (.normal v)

def replace (filter : JSONWrite.Filter) (i : ObjectId) (k : Text)
    (v : Objects.Value) : JSONEffect.Op S Objects.Value :=
  match filter with
  | .call f => lift fun h => ops.call h f (.object i) [.primitive (.text k),v]
  | _ => .done (.normal v)

def unbox : Objects.Value → JSONEffect.Op S Prepared
  | .object i => lift fun h => ops.unbox h i
  | v => .done (.normal (.value v))

def prepare (filter : JSONWrite.Filter) (i : ObjectId) (k : Text) : JSONEffect.Op S Prepared :=
  JSONEffect.proceed (lift fun h => ops.getV h (.object i) k) fun v =>
    JSONEffect.proceed (hook ops k v) fun z =>
      JSONEffect.proceed (replace ops filter i k z) (unbox ops)

variable (f : JSONWrite.Filter) (i : ObjectId) (k : Text) (v : Objects.Value) (s : Heap S)

theorem hooked : effect (hook ops k v) s = JSONWrite.hook ops k v s := by
  rw [hook,JSONWrite.hook]
  cases JSONWrite.possibleHook v
  · rfl
  · change effect (JSONEffect.proceed _ _) _ = _
    rw [followed,lifted]
    refine chain rfl fun fn t => ?_
    cases fn with
    | object id =>
      dsimp only
      cases ops.callable id
      · rfl
      · exact lifted _ _
    | _ => rfl

theorem replaced : effect (replace ops f i k v) s = JSONWrite.replace ops f i k v s := by
  cases f with
  | call => exact lifted _ _
  | _ => rfl

theorem unboxed : effect (unbox ops v) s = JSONWrite.unpack ops v s := by
  cases v with
  | object => exact lifted _ _
  | _ => rfl

theorem prepared : effect (prepare ops f i k) s = JSONWrite.prepare ops f s i k := by
  rw [prepare,JSONWrite.prepare,followed,lifted]
  refine chain rfl fun x t => ?_
  rw [followed,hooked]
  refine chain rfl fun y u => ?_
  rw [followed,replaced]
  exact chain rfl fun z w => unboxed ops z w

theorem observed {out : Outcome S Prepared} :
    JSONEffect.Emit (prepare ops f i k) s out ↔ JSONWrite.Prepare ops f s i k out := by
  rw [JSONEffect.emitted,prepared]
  exact JSONWrite.prepare_model f s i k out

end JsProof.JSCert.Registered.JSONWritePrepare
