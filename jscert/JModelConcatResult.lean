import JModelArraySource
import Test262ArrayConcatCreate
import Test262ArrayConcatClass

/-!
The constructor phase supplies the initial heap. The returned identity,
not an independently selected object, is then inspected in the postcall
heap. The absent-prototype case reads the built-in without invoking it.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.ConcatResult
open Test262 ArraySegment
open Test262.IteratorCells (Memory)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

namespace Receiver
open Test262.ArrayConcatClass

def call (p : ArrayConcatClass.Program) : Part Memory :=
  deliver p.invoke p.Invoked (fun ok => invoked ok) fun i =>
    update (fun t => p.inspect t i) (fun t => p.Inspected t i) (fun ok => inspected ok)

theorem observations {p : ArrayConcatClass.Program} {z} :
    (∃ h, p.Constructed h ∧ (call p).seen h z) ↔ p.Completed z := by
  constructor
  · rintro ⟨h,built,i,t,hit,test⟩
    exact ⟨h,i,t,built,hit,test⟩
  · rintro ⟨h,i,t,built,hit,test⟩
    exact ⟨h,built,i,t,hit,test⟩

theorem trace {p : ArrayConcatClass.Program} {z} :
    (∃ h, p.construct = some h ∧ Trace (call p) h z) ↔ p.run = some z :=
  launched

theorem replay (p : ArrayConcatClass.Program) (ok : verify p = true) :
    Replay p.construct (call p) := by
  unfold verify at ok
  cases hit : p.run with
  | none => rw [hit] at ok; cases ok
  | some z => exact checked hit

theorem file :
    Pass mode src ↔ Accepted sys s lexAll parse mode src (fun p =>
      ∃ h z, p.Constructed h ∧ (call p).seen h z) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,seen⟩
    obtain ⟨h,built,rest⟩ := observations.mpr seen
    exact ⟨h,z,built,rest⟩
  · rintro ⟨h,z,built,rest⟩
    exact ⟨z,observations.mp ⟨h,built,rest⟩⟩

end Receiver

namespace Inherited
open Test262.ArrayConcatCreate
open Test262.ArrayConcatItems (Reads)
open Test262.ArrayThis (methodId checkedField checked_get)

def call (old : Nat) (arg : Input) : Part Memory :=
  deliver (fun h => invoke h old arg) (fun h => Invoked h old arg) (fun ok => invoked ok) fun i =>
    update (fun t => probe arg old t i) (fun t => Probed arg old t i) (fun ok => probed ok)

def method : Part Memory :=
  gate resolved Resolved (fun ok => resolved_ok ok)
    (ArraySegment.inspect (fun h => checkedField h methodId protoKey .undef)
      (fun h => Reads h methodId protoKey .undef) (fun ok => checked_get ok))

theorem observations {old arg z} :
    (∃ h, Installed old h ∧ (call old arg).seen h z) ↔ Completed old arg z := by
  constructor
  · rintro ⟨h,built,i,t,hit,test⟩
    exact ⟨h,i,t,built,hit,test⟩
  · rintro ⟨h,i,t,built,hit,test⟩
    exact ⟨h,built,i,t,hit,test⟩

theorem trace {old arg z} :
    (∃ h, setup old = some h ∧ Trace (call old arg) h z) ↔ ArrayConcatCreate.run old arg = some z :=
  launched

theorem method_trace {h z} : Trace method h z ↔ noPrototype h = true ∧ h = z := by
  rw [trace_iff,noPrototype]
  change ((guard (resolved h) : Option Unit) >>= fun _ =>
    if checkedField h methodId protoKey .undef then some h else none) = some z ↔ _
  have both (a b : Bool) :
      ((guard a : Option Unit) >>= fun _ => if b then some h else none) =
      (if a && b then some h else none) := by cases a <;> cases b <;> rfl
  rw [both]
  cases resolved h && checkedField h methodId protoKey .undef with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true =>
    exact ⟨fun ok => ⟨rfl,Option.some.inj ok⟩,fun ⟨_,eq⟩ => congrArg some eq⟩

def seed : ArrayConcatCreate.Program → Option Memory
  | .missingPrototype => some initial
  | .inherited old _ => setup old

def code : ArrayConcatCreate.Program → Part Memory
  | .missingPrototype => method
  | .inherited old arg => call old arg

theorem replay {helper} (p : ArrayConcatCreate.Program) (ok : verify helper p = true) :
    Replay (seed p) (code p) := by
  cases p with
  | missingPrototype =>
    have tr : Trace method initial initial :=
      method_trace.mpr ⟨(Bool.and_eq_true_iff.mp ok).2,rfl⟩
    exact ⟨_,_,rfl,tr,tr.retains⟩
  | inherited old arg =>
    have yes : (ArrayConcatCreate.run old arg).isSome = true :=
      (Bool.and_eq_true_iff.mp ok).2
    cases hit : ArrayConcatCreate.run old arg with
    | none => rw [hit] at yes; cases yes
    | some z => exact checked hit

def Result (helper : Bool) : ArrayConcatCreate.Program → Prop
  | .missingPrototype => helper = false ∧ method.seen initial initial
  | .inherited old arg => helper = true ∧ ∃ h z, Installed old h ∧ (call old arg).seen h z

theorem file {helper} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (Result helper) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun p => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  cases p with
  | missingPrototype =>
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c,rfl⟩,fun ⟨a,b,c,_⟩ => ⟨a,b,c⟩⟩
  | inherited old arg =>
    constructor
    · rintro ⟨a,z,seen⟩
      obtain ⟨h,built,rest⟩ := observations.mpr seen
      exact ⟨a,h,z,built,rest⟩
    · rintro ⟨a,h,z,built,rest⟩
      exact ⟨a,z,observations.mp ⟨h,built,rest⟩⟩

end Inherited
end JsProof.JSCert.Registered.ConcatResult
