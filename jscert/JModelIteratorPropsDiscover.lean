import JModelIteratorReceipt
import Test262IteratorProps

/-!
Discover Iterator.prototype by allocating the array and invoking its iterator method. Both prototype lookups use the heap that survives the call.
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

open Flow.Linear (lookup test)
open IteratorStream (iteratorKey)

def array (env : IteratorStream.Env) (xs : List Values.Datum) : Code Memory V :=
  fetch (Arrays.literal (some arrayProto) (xs.map fun v => some (.primitive v))) fun a =>
    .read fun s =>
      let (i,h) := s.allocate a
      .write h <| .read fun allocated =>
        fetch (IteratorStream.access env allocated i iteratorKey) fun
          | (.normal v,t) => .write t <| insist (!(data t).invalid) (.done v)
          | _ => .blocked "array iterator"

theorem array_eq (env : IteratorStream.Env) (xs : List Values.Datum) (s : Memory) :
    effect (array env xs) s = IteratorStream.openArray ⟨env,s⟩ xs := by
  rw [array,IteratorStream.openArray,Flow.Linear.lookup]
  cases Arrays.literal (some arrayProto) (xs.map fun v => some (.primitive v)) with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind,effect]
    rw [Flow.Linear.lookup]
    cases IteratorStream.access env (s.allocate a).2 (s.allocate a).1 iteratorKey with
    | none => rfl
    | some r =>
      obtain ⟨exit,h⟩ := r
      cases exit with
      | normal =>
        dsimp only [Option.bind_eq_bind,Option.bind,effect]
        rw [Flow.Linear.test]; rfl
      | _ => rfl

def discover : Code Memory Unit :=
  (array IteratorShape.ordinary []).bind fun
    | .object i => .read fun h =>
      fetch (IteratorProps.parentOf h i) fun p =>
        fetch (IteratorProps.parentOf h p) fun j =>
          insist (decide (j = iterProto)) (.done ())
    | _ => .blocked "iterator receiver"

theorem discovery (draft : Bool) :
    store discover (realm draft) = IteratorProps.discover draft := by
  rw [discover,store_bind,array_eq,IteratorProps.discover]
  cases IteratorStream.openArray ⟨IteratorShape.ordinary,realm draft⟩ [] with
  | none => rfl
  | some r =>
    obtain ⟨v,h⟩ := r
    cases v with
    | object i =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [store_read,store_fetch]
      cases IteratorProps.parentOf h i with
      | none => rfl
      | some p =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [store_fetch]
        cases IteratorProps.parentOf h p with
        | none => rfl
        | some =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [store_test]; rfl
    | _ => rfl

def method (draft : Bool) (i : ObjectId) {A : Type} (next : Code Memory A) : Code Memory A :=
  .read fun h =>
    insist (decide (staticRead h i (IteratorProps.methodKey draft) =
      some (.object (IteratorProps.method draft)))) next

theorem method_eq {A : Type} (draft : Bool) (i : ObjectId) (next : Code Memory A) (h : Memory) :
    result (method draft i next) h =
      (IteratorProps.findMethod draft h i >>= fun _ => result next h) :=
  IteratorReceipt.guardStep _ _ _

theorem resolved {A : Type} {draft : Bool} {h t : Memory} {i : ObjectId}
    {a : A} {k : Code Memory A} (ok : Ends (method draft i k) h a t) :
    Ends k h a t ∧ ∀ calls, Get calls h i (IteratorProps.methodKey draft) (.object i)
      h.nodes.length (.normal (.object (IteratorProps.method draft)),h) := by
  rw [method,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked] at ok
  exact ⟨ok.2,IteratorPlan.static_get (of_decide_eq_true ok.1)⟩

end JsProof.JSCert.Registered.IteratorClients
