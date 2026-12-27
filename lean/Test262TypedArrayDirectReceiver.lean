import Test262TypedArrayWritePath
import Test262TypedArrayConstructorRead

/-! Construction and one explicit Reflect.set receiver. The ordinary
object projection only represents fresh objects. The view identity
and the backing block use the branded typed-array allocation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDirectWrite
open Objects TypedArrays
open TypedArrayWrite (Layout State Primitive Sent send send_iff)
open TypedArrayStates (targetId target)
open TypedArraySetup (Request Built)

def layout (k : Element) (count : Nat) (little : Bool) : Layout :=
  ⟨targetId,((Request.direct count).layout k .passthrough).view,little⟩

def empty (k : Element) (count : Nat) (h : Heap S) : State S :=
  ⟨.live ((Request.direct count).capacity k),DataViews.zeros,h⟩

def Validated (k : Element) (count : Nat) :=
  (Request.direct count).ok k = true ∧ Built (.direct count) k .passthrough

theorem validated (ok : (Request.direct count).ok k = true) : Validated k count :=
  ⟨ok,TypedArraySetup.built (flags := ⟨false,false,false⟩) ok (.head _)⟩

inductive Recipient where
  | plain
  | primitive (text : Values.Text)
  | prototype
  deriving Repr, Lean.ToExpr

def Recipient.base : Recipient → ObjectId
  | .prototype => 1
  | _ => targetId

def Recipient.value : Recipient → Objects.Value
  | .plain => .object 1
  | .primitive text => .primitive (.text text)
  | .prototype => target

def Recipient.heap (r : Recipient) : Heap Nat :=
  let o : Object := match r with
    | .prototype => {prototype := some targetId}
    | _ => {}
  ⟨[{},o,{}],0⟩

theorem Recipient.reaches (r : Recipient) (count : Nat) (key : Key) (little : Bool) :
    TypedArrayWrite.Reaches (layout .int32 count little) (empty .int32 count r.heap)
      key 2 r.base := by
  cases r with
  | plain | primitive => exact .here
  | prototype =>
    exact .miss (o := {prototype := some targetId}) (parent := targetId)
      (by change 1 ≠ targetId;decide) rfl rfl rfl .here

def poison : Calls S := fun _ _ _ h => (.typeError,h)

def counter (value : Nat) : Primitive Nat := fun input s =>
  if input = 2 ∧ s.heap.extra = 0 then
    some (.normal (.number (.ofNat value)),{s with heap := {s.heap with extra := 1}})
  else none

structure Forward where
  receiver : Recipient
  count : Nat
  returned : Nat
  key : Key
  calls : Nat
  readKey : Option Key
  deriving Repr, Lean.ToExpr

def identity (h : Heap Nat) : Option Key → Bool
  | none => true
  | some key => decide (get poison h 1 key (.object 1) 1 = some (.normal (.object 2),h))

def ReadObject (h : Heap Nat) : Option Key → Prop
  | none => True
  | some key => Get poison h 1 key (.object 1) 1 (.normal (.object 2),h)

theorem identity_iff : identity h key = true ↔ ReadObject h key := by
  cases key with
  | none => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | some => rw [identity,ReadObject,decide_eq_true_eq,get_iff]

def Forward.run (p : Forward) (little : Bool) : Bool :=
  (Request.direct p.count).ok .int32 &&
    match send (counter p.returned) poison (layout .int32 p.count little)
        (empty .int32 p.count p.receiver.heap) 2 p.receiver.base p.key (.object 2) p.receiver.value with
    | some (.normal true,t) => decide (t.heap.extra = p.calls) && identity t.heap p.readKey
    | _ => false

def Forward.Passed (p : Forward) (little : Bool) :=
  Validated .int32 p.count ∧ ∃ t,
    Sent (counter p.returned) poison (layout .int32 p.count little)
      (empty .int32 p.count p.receiver.heap) 2 p.receiver.base p.key (.object 2) p.receiver.value
      (.normal true,t) ∧ t.heap.extra = p.calls ∧ ReadObject t.heap p.readKey

theorem Forward.run_iff (p : Forward) (little : Bool) : p.run little = true ↔ p.Passed little := by
  rw [run,Bool.and_eq_true]
  constructor
  · rintro ⟨size,ok⟩
    cases hit : send (counter p.returned) poison (layout .int32 p.count little)
        (empty .int32 p.count p.receiver.heap) 2 p.receiver.base p.key (.object 2) p.receiver.value with
    | none => rw [hit] at ok;cases ok
    | some out =>
      rw [hit] at ok
      obtain ⟨answer,t⟩ := out
      cases answer with
      | typeError | throwValue => cases ok
      | normal yes =>
        cases yes with
        | false => cases ok
        | true =>
          have final := (Bool.and_eq_true _ _).mp ok
          exact ⟨validated size,t,send_iff.mp hit,of_decide_eq_true final.1,identity_iff.mp final.2⟩
  · rintro ⟨size,t,done,calls,seen⟩
    rw [send_iff.mpr done];dsimp only
    rw [Bool.and_eq_true,decide_eq_true_eq,identity_iff]
    exact ⟨size.1,calls,seen⟩

end JsProof.Test262.TypedArrayDirectWrite
