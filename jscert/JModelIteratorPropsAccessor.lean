import JModelIteratorPropsRecord
import JModelIteratorPropertyAccess

/-!
Keep the setter and getter identities from the same materialized descriptor. Check both an ordinary property read and a detached getter call after each mutation.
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

def accessors (s : Site) : Code Memory Unit :=
  (record s).bind fun i => .read fun t =>
    insist (decide (staticRead t i IntrinsicOwn.Part.getter.key = some (.object s.getter))) <|
    insist (decide (staticRead t i IntrinsicOwn.Part.setter.key = some (.object s.setter)))
      (.done ())

theorem accessors_eq (s : Site) (h : Memory) :
    store (accessors s) h = IteratorProps.Accessor.load s h := by
  rw [accessors,store_bind,record_eq,IteratorProps.Accessor.load]
  apply continue_eq
  rintro ⟨i,t⟩
  rw [store_read,store_test,store_test]
  rfl

def observeAccessor (s : Site) (q : Observation) : Code Memory Unit :=
  (IteratorProperty.load (call s) iterProto s.key).bind fun
    | .normal v => .read fun t =>
      insist (!(data t).invalid) <|
      insist (decide (v = expected q.property)) <|
        (emit (call s s.getter .undef [])).bind fun
          | .normal w => insist (decide (w = expected q.detached)) (.done ())
          | _ => .blocked "abrupt detached getter"
    | _ => .blocked "abrupt getter"

theorem observeAccessor_eq (s : Site) (q : Observation) (h : Memory) :
    store (observeAccessor s q) h = IteratorProps.Accessor.verify s h q := by
  rw [observeAccessor,store_bind,IteratorProperty.load_eq,IteratorProps.Accessor.verify]
  apply continue_eq
  rintro ⟨exit,t⟩
  cases exit with
  | normal v =>
    rw [store_read,store_test,store_test,store_bind,emit_effect,IteratorProps.Accessor.detached]
    apply continue_eq
    intro _
    apply continue_eq
    intro _
    rw [IteratorProps.Accessor.detached]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_test]; rfl
  | _ => rfl

theorem observed {s : Site} {q : Observation} {h t : Memory}
    (run : Ends (observeAccessor s q) h () t) :
    Get (call s) h iterProto s.key (.object iterProto) h.nodes.length
      (.normal (expected q.property),t) ∧ s.value = expected q.detached := by
  rw [relation,store_iff,observeAccessor_eq] at run
  exact IteratorProps.Accessor.observed run

end JsProof.JSCert.Registered.IteratorClients
