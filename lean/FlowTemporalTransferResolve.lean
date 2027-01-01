import FlowTemporalTransferReceiver

/-!
Follow the constructor or method path from the intrinsic root.
Only an instance call additionally reads a method on the receiver.
The dispatch check includes the actual callable slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransferComposition
open Objects Objects.Temporal TemporalTransfer
open Values (Number Text)
open TemporalConstruct (Input)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (Realm text)
open Flow (Runs)
open TemporalWorld (Machine ensure ensure_iff)
open TemporalZoneComposition (Models Plan Code Trace seq seq_iff bind_iff lift lift_iff lifted_step
  unchanged unchangedLabels chain Preserved Executes models_iff)
variable {S A : Type} {sys : Machine S} {w t u : World S} {i j : Nat} {n : Int}
  {zs zt zu : Zones} {r : Realm} {e : Endpoints} {strict : Bool} {global : Object}
  {x y : Text} {z : Zone} {m : Method} {v : Option Payload} {a : Action}
  {p : TemporalTransfer.Program} {b : Block} {name : String} {expected : Text}


def member (r : Realm) (m : Method) (i : ObjectId) : TemporalWorld.Code S Unit :=
  if m.constructor then .done ()
  else TemporalWorld.checkAt 2 i (key m.name) (.object r.fn)

def Member (r : Realm) (m : Method) (i : ObjectId) (w : World S) :=
  m.constructor = false → ∀ call, Get call w.heap i (key m.name) (.object i) 2
    (.normal (.object r.fn),w.heap)

theorem member_iff : Runs sys (member r m i) w () t ↔ Member r m i w ∧ w = t := by
  unfold member Member
  cases h : m.constructor with
  | true =>
    rw [ite_eq_left rfl,Runs.done_iff,and_iff_right rfl]
    exact ⟨fun eq => ⟨(fun impossible => nomatch impossible),eq⟩,fun ok => ok.2⟩
  | false =>
    rw [ite_eq_right (by decide : false ≠ true),TemporalWorld.checkAt_iff]
    exact ⟨fun ok => ⟨fun _ => ok.1,ok.2⟩,fun ok => ⟨ok.1 rfl,ok.2⟩⟩

def resolve (strict : Bool) (global : Object) (r : Realm) (m : Method)
    (v : Option Payload) (i : ObjectId) : TemporalWorld.Code S Unit :=
  TemporalWorld.seq (receiver r m v i) <|
  TemporalWorld.seq (TemporalWorld.path strict global r.root (callable r m) (target m)) <|
  TemporalWorld.seq (member r m i) (ensure (r.calls (callable r m)))

def Resolved (strict : Bool) (r : Realm) (m : Method) (v : Option Payload) (i : ObjectId)
    (w : World S) :=
  Receiver r m v i w ∧ r.calls (callable r m) = true ∧ (target m).Listed ∧
  TemporalBuiltin.Resolved strict w.heap r.root (callable r m) (target m) ∧ Member r m i w

theorem resolve_iff :
    Runs sys (resolve strict global r m v i) w () t ↔ Resolved strict r m v i w ∧ w = t := by
  rw [resolve,reads receiver_iff,TemporalWorld.path_step,reads member_iff,ensure_iff]
  exact ⟨fun ⟨src,path,read,call,same⟩ => ⟨⟨src,call,
    TemporalBuiltin.listed (by cases m <;> rfl),path,read⟩,same⟩,
    fun ⟨⟨src,call,_,path,read⟩,same⟩ => ⟨src,path,read,call,same⟩⟩

end JsProof.Test262.TemporalTransferComposition
