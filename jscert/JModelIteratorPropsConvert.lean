import JModelIteratorPropsAccessor
import FlowClassToPrimitiveExotic

/-!
The value concatenated into the receiver's old property is obtained by full conversion. The setter will receive the original sentinel, including its object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open IteratorProps (Observation Trial Write)
open IteratorProps.Accessor (call expected)
open Flow.Linear (sequence continue_eq store_then)

open IteratorProps.Accessor (conversion object)
open Flow.Linear (machine implementation_eq)

def concatenate (v : V) (label : Values.Text) : Code Memory V :=
  (Flow.Coercion.run (Flow.Coercion.methods conversion)
    Symbols.Constant.toPrimitive.id none v).bind fun
      | .normal (.primitive (.text text)) => .done (.primitive (.text (text ++ label)))
      | _ => .blocked "sentinel conversion"

theorem concatenate_eq (v : V) (label : Values.Text) (h : Memory) :
    effect (concatenate v label) h = IteratorProps.Accessor.concatenate h v label := by
  rw [concatenate,sequence,
    implementation_eq (Flow.Coercion.run_iff (Flow.Coercion.models machine conversion) ..),
    IteratorProps.Accessor.concatenate]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal x =>
    cases x with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | _ => rfl

def readBack (i : ObjectId) (s : Site) (v : V) : Code Memory Unit :=
  .read fun z => insist (!(data z).invalid) <|
    insist (decide (staticRead z i s.key = some v)) (.done ())

theorem readBack_eq (i : ObjectId) (s : Site) (v : V) (z : Memory) :
    store (readBack i s v) z = (do
      guard (!(data z).invalid)
      guard (decide (staticRead z i s.key = some v))
      return z) := by
  rw [readBack,store_read,store_test,store_test]
  rfl

def existing (s : Site) (v : V) (label : Values.Text) : Code Memory Unit :=
  (emit fun h => h.allocate object).bind fun i =>
    (concatenate v label).bind fun old => .read fun u =>
      fetch (u.node i) fun receiver => insist (decide (receiver = object)) <|
        .write (u.setNode i (receiver.put s.key (.fresh old))) <|
          (emit (call s s.setter (.object i) [v])).bind fun
            | .normal _ => readBack i s v
            | _ => .blocked "direct write to existing property"

theorem existing_eq (s : Site) (v : V) (label : Values.Text) (h : Memory) :
    store (existing s v label) h = IteratorProps.Accessor.existing s h v label := by
  rw [existing,store_bind,emit_effect,IteratorProps.Accessor.existing]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,concatenate_eq]
  apply continue_eq
  rintro ⟨old,u⟩
  rw [store_read,store_fetch]
  apply continue_eq
  intro receiver
  rw [store_test]
  apply continue_eq
  intro _
  rw [store_write,store_bind,emit_effect]
  generalize call s s.setter _ _ _ = reply
  obtain ⟨r,t⟩ := reply
  cases r with
  | normal => exact readBack_eq _ _ _ _
  | _ => rfl

end JsProof.JSCert.Registered.IteratorClients
