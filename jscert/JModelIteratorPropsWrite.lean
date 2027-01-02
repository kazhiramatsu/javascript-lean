import JModelIteratorPropsConvert
import JModelIteratorPropsReject

/-!
The same sentinel is used for a write through a frozen prototype and for an existing own property. Every phase keeps its writes and performs both getter checks before proceeding.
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

def child (s : Site) (v : V) : Code Memory Unit :=
  (emit fun h => h.allocate {prototype := some iterProto}).bind fun i =>
    (Flow.Linear.update IteratorProps.Accessor.freeze).bind fun _ =>
      (IteratorProperty.assign (call s) i s.key v).bind fun
        | .normal true => readBack i s v
        | _ => .blocked "inherited setter"

theorem child_eq (s : Site) (v : V) (h : Memory) :
    store (child s v) h = IteratorProps.Accessor.child s h v := by
  rw [child,store_bind,emit_effect,IteratorProps.Accessor.child]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_then,update_eq]
  apply continue_eq
  intro u
  rw [store_bind,IteratorProperty.assign_eq]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal b =>
    cases b with
    | true => exact readBack_eq _ _ _ _
    | false => rfl
  | _ => rfl

def write (w : Write) : Code Memory Unit :=
  let s := w.site
  discover.bind fun _ =>
    (emit fun h => IteratorProps.Accessor.sentinel h w.sentinel).bind fun v =>
      (accessors s).bind fun _ =>
        (observeAccessor s w.first).bind fun _ =>
          (trials s w.bad).bind fun _ =>
            (observeAccessor s w.afterTrials).bind fun _ =>
              (child s v).bind fun _ =>
                (observeAccessor s w.afterChild).bind fun _ =>
                  (existing s v w.label).bind fun _ =>
                    observeAccessor s w.afterOwn

theorem write_eq (w : Write) :
    store (write w) (realm false) = IteratorProps.Accessor.write w := by
  rw [write,store_then,discovery,IteratorProps.Accessor.write]
  apply continue_eq
  intro h
  rw [store_bind,emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_then,accessors_eq]
  apply continue_eq; intro _
  rw [store_then,observeAccessor_eq]
  apply continue_eq; intro _
  rw [store_then,trials_eq]
  apply continue_eq; intro _
  rw [store_then,observeAccessor_eq]
  apply continue_eq; intro _
  rw [store_then,child_eq]
  apply continue_eq; intro _
  rw [store_then,observeAccessor_eq]
  apply continue_eq; intro _
  rw [store_then,existing_eq]
  apply continue_eq; intro _
  exact observeAccessor_eq _ _ _

theorem write_iff {w : Write} {t : Memory} :
    Ends (write w) (realm false) () t ↔ IteratorProps.Accessor.write w = some t := by
  rw [relation,store_iff,write_eq]

end JsProof.JSCert.Registered.IteratorClients
