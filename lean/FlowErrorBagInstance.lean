import FlowErrorFamilyInvoke
import FlowClassLineage
import FlowErrorTextConvert
import FlowClassOrdinaryBuild
import Test262ErrorReceiverBag

/-!
The bag starts with a real instance of the Error intrinsic. The
descriptor getter tests its own receiver by reading the constructor's
prototype and walking from the receiver's first parent. The probe's
fallback discards a missing or exceptional test as specified by this
harness. A successful probe allocates a fresh field descriptor and logs
the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorReceiverBagComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorReceiverBag (Memory V Events key handler instanceOps origin initial)
open ErrorTextComposition (Operation)
open Objects (Heap ObjectId Key)
open Values (Text)
variable {h t : Memory} {i j : ObjectId} {v : V} {k : Key} {s : Text}
  {p : ErrorReceiverBag.Program}

open Flow.PrototypeGraph (contains contains_effect)
open Flow.OrdinaryAccess (fresh)

def Created (s : Text) :=
  Trace (ErrorFamilyComposition.invoke "Error" true (.given s)) initial (.object 17) (origin s)

theorem created_iff :
    Created s ↔ initial.invoke "Error" true (.given s) = some (.object 17,origin s) :=
  ErrorFamilyComposition.invoke_iff

theorem created (s : Text) : Created s := created_iff.mpr (ErrorReceiverBag.created s).1

def inspect : V → Operation Events Bool
  | .object id =>
    (AnnexIteration.read ArraySize.inert 3 (key "prototype") (.object 3) 4).bind fun
    | .normal (.object parent) => (contains id parent).bind fun hit => .done (.normal hit)
    | .throwValue e => .done (.throwValue e)
    | _ => .done .typeError
  | _ => .done (.normal false)

theorem inspect_eq (v : V) (w : Memory) :
    effect (inspect v) w = ErrorReceiverBag.inspect w v := by
  cases v with
  | object id =>
    rw [inspect,sequence,AnnexIteration.read_eq]
    change (_ >>= _) = (Objects.get ArraySize.inert w 3 (key "prototype") (.object 3) 4 >>=
      Objects.HasInstance.next instanceOps id)
    apply continue_eq
    rintro ⟨status,u⟩
    cases status with
    | normal ret =>
      cases ret with
      | object parent =>
        rw [sequence,contains_effect]
        change _ = ((Objects.Lineage.contains u id parent) >>= _)
        cases Objects.Lineage.contains u id parent <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem inspect_iff {status : Objects.Completion Bool} : Trace (inspect v) h status t ↔
    Objects.HasInstance.ResultOf instanceOps h (.object 3) v (status,t) := by
  rw [Trace,trace_iff,inspect_eq,ErrorReceiverBag.inspect,Objects.HasInstance.run_iff]

def probe (value : V) : Operation Events V :=
  .read fun w => (snapshot w (inspect value)).bind fun
  | some (.normal hit,u) => .write u <|
    (fresh EnumerateOwnFlag.fresh).bind fun id => .read fun next =>
      .write {next with extra := (value,hit)::u.extra} (.done (.normal (.object id)))
  | _ => .done .typeError

theorem probe_eq (value : V) (w : Memory) :
    effect (probe value) w = some (ErrorReceiverBag.probe w value) := by
  rw [probe,effect,sequence,snapshot_eq,inspect_eq,ErrorReceiverBag.probe]
  rcases ErrorReceiverBag.inspect w value with _|⟨_|_|_,_⟩ <;> rfl

def fire (fn : ObjectId) : Flow.OrdinaryAccess.Dispatcher Events Empty Empty :=
  fun id self args =>
    if id == fn && args.isEmpty then probe self else .done .typeError

theorem dispatches (fn : ObjectId) :
    Flow.OrdinaryAccess.Dispatches machine (fire fn) (handler fn).call := by
  intro id self args w c u
  rw [runs_iff]
  dsimp only [fire,handler]
  cases (id == fn && args.isEmpty) with
  | false => exact Iff.rfl
  | true => rw [ite_eq_left rfl,ite_eq_left rfl,probe_eq]

end JsProof.Test262.ErrorReceiverBagComposition
