import Test262StringThisFailureRealm
import ObjectInvoke

/-! EvaluateCall on String.prototype[k].call(receiver). A missing
callee is rejected before invocation. The brand-checked bodies and
the zero-argument String call differ from the common nullish guard. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.StringThisFailure
open Objects
open Values (Text Number)
open StringScripts (World State proto getter)
open PrimitiveHome (key)

inductive Receiver where
  | null
  | absent
  deriving Repr, Lean.ToExpr

def Receiver.value : Receiver → Objects.Value
  | .null => .primitive .null
  | .absent => .undef

def Receiver.spelling : Receiver → Text
  | .null => Assignments.ascii "null"
  | .absent => Assignments.ascii "undefined"

theorem interpolated (r : Receiver) :
    Strings.toText StringScripts.operations heap r.value =
      some (.normal r.spelling,heap) := by cases r <;> rfl

def brand : Nat → Option BoxedBrand.Method
  | 5 => some .stringText
  | 11 => some .stringValue
  | _ => none

theorem brand_slots :
    prototype.own (key "toString") = some (Slot.member 5).desc ∧
    prototype.own (key "valueOf") = some (Slot.member 11).desc := ⟨rfl,rfl⟩

def MethodBody (r : Receiver) (i : Nat) : Prop :=
  match brand i with
  | some m => ∀ ss, BoxedBrand.invoke m ss r.value [] = .typeError
  | none => Strings.Require.Immediate heap [r.value]

theorem halted (r : Receiver) (i : Nat) : MethodBody r i := by
  unfold MethodBody
  split
  next =>
    have refused (m : BoxedBrand.Method) (ss : BoxedBrand.Slots) :
        BoxedBrand.invoke m ss r.value [] = .typeError := by
      cases r <;> cases m <;> rfl
    exact refused _
  next => exact Strings.Require.immediate_iff.mpr (by cases r <;> rfl)

inductive Applied (r : Receiver) : Slot → Objects.Completion Objects.Value → Prop
  | length : Get getter heap 2 (key "call") Slot.width.value 2 (.normal .undef,heap) →
      (∀ ops, Invocation.apply ops heap Slot.width.value [r.value] .undef =
        some (.typeError,heap)) → Applied r .width .typeError
  | construct : findsCall 5 → Strings.Require.supplied [r.value] = [] →
      Strings.Creation.Converted StringScripts.operations heap false .missing (.normal s,heap) →
      Applied r .construct (.normal (.primitive (.text s)))
  | member : findsCall (6+i) → Strings.Require.receiver [r.value] = r.value →
      Strings.Require.supplied [r.value] = [] → MethodBody r i →
      Applied r (.member i) .typeError

def Call (r : Receiver) (k : Key) (out : Objects.Completion Objects.Value) :=
  ∃ a : Slot, Get getter heap 4 k (.object 4) 2 (.normal a.value,heap) ∧ Applied r a out

def result (k : Key) : Objects.Completion Objects.Value :=
  if k = key "constructor" then .normal (.primitive (.text [])) else .typeError

theorem called (r : Receiver) (listed : k ∈ prototype.ownKeys) : Call r k (result k) := by
  obtain ⟨a,validSlot,hit⟩ := installed listed
  refine ⟨a,read hit,?_⟩
  cases a with
  | width =>
    have eq : k = key "length" := of_decide_eq_true validSlot
    rw [eq]
    exact .length missing (fun _ => rfl)
  | construct =>
    have eq : k = key "constructor" := of_decide_eq_true validSlot
    rw [eq]
    exact .construct string_constructor rfl .missing
  | member i =>
    have bound : k ≠ key "constructor" ∧ i ≤ 48 := of_decide_eq_true validSlot
    rw [result,ite_eq_right bound.1]
    exact .member (method bound.2) rfl rfl (halted r i)

theorem symbol (r : Receiver) : Call r iterator .typeError :=
  ⟨.member 48,iterator_method.1,.member iterator_method.2 rfl rfl (halted r 48)⟩

end JsProof.Test262.StringThisFailure
