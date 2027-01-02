import JModelNumberInvoke
import JModelBoxMethod

/-!
For a direct call, evaluate the receiver before resolving the method.
For a borrowed call, resolve the alias or data method and Function.call
before evaluating the explicit receiver. Both paths use ordinary Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
variable {item : NumberFormat.Input} {i : Objects.ObjectId} {detached : Bool}

def evaluate (item : NumberFormat.Input) : Code World V :=
  .action (fun s => NumberFormat.eval s item) "unsupported number method operand"

theorem evaluated :
    Runs machine (evaluate item) h self t ↔ Evaluated h self t item :=
  Runs.action_iff.trans eval_iff

def direct (m : Method) (self : V) : Code World V :=
  fetch (base self) fun i =>
    (BoxMethod.load i (key m.label) self (.object m.id)).bind fun _ => .done self

theorem direct_iff {v : V} :
    Runs machine (direct m self) h v t ↔ Member h m self ∧ self = v ∧ h = t := by
  rw [direct,fetching]
  constructor
  · rintro ⟨id,found,run⟩
    obtain ⟨data,done⟩ := BoxMethod.picked.mp run
    exact ⟨⟨id,found,data,same_data data.1 self⟩,Runs.done_iff.mp done⟩
  · rintro ⟨⟨id,found,data,_⟩,rfl,rfl⟩
    exact ⟨id,found,BoxMethod.picked.mpr ⟨data,.done⟩⟩

def linked (m : Method) (detached : Bool) (item : NumberFormat.Input) : Code World V :=
  let k := (BoxMethod.load m.id (key "call") (.object m.id) (.object callId)).bind fun _ =>
    evaluate item
  if detached then .read fun s => require (ObjectBox.lookup s m.label = some (.object m.id)) k
  else (BoxMethod.load Brand.number.prototype (key m.label)
    (.object Brand.number.prototype) (.object m.id)).bind fun _ => k

theorem linked_iff :
    Runs machine (linked m detached item) h self t ↔
    Borrowed h m detached ∧ Evaluated h self t item := by
  cases detached with
  | false =>
    change Runs machine ((BoxMethod.load ..).bind _) h self t ↔ _
    rw [BoxMethod.picked,BoxMethod.picked,evaluated,Borrowed,and_assoc]
    rfl
  | true =>
    change Runs machine (.read _) h self t ↔ _
    rw [Runs.read_iff,require_iff,BoxMethod.picked,evaluated,Borrowed,and_assoc]
    rfl

def resolve (req : Request) : Code World V :=
  match req.route with
  | .direct => (evaluate req.self).bind (direct req.method)
  | .through => linked req.method false req.self
  | .detached => linked req.method true req.self

theorem resolve_iff :
    Runs machine (resolve req) h self t ↔ Resolved h req self t := by
  rw [resolve,Resolved]
  cases req.route with
  | through | detached => exact linked_iff
  | direct =>
    rw [Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,rest⟩
      obtain ⟨member,rfl,rfl⟩ := direct_iff.mp rest
      exact ⟨evaluated.mp first,member⟩
    · rintro ⟨ev,member⟩
      exact ⟨_,_,evaluated.mpr ev,direct_iff.mpr ⟨member,rfl,rfl⟩⟩

end JsProof.JSCert.Registered.NumberMethod
