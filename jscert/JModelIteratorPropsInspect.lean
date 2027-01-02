import JModelIteratorPropsRecord

/-!
Inspect the requested fields of the newly created descriptor object in source order. An absent field is read as undefined through the ordinary prototype lookup.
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

open IteratorProps (Inspection)
open IteratorReceipt (load step pull guardStep)

def check (i : ObjectId) (site : Site) (a : Inspection) : Code Memory Unit :=
  .read fun h => fetch (IteratorProps.dataRead h i a.part.key) fun raw =>
    fetch (IteratorProps.project site a.typeOf raw) fun value =>
      insist (decide (value = .primitive a.expected)) (.done ())

theorem check_eq (i : ObjectId) (site : Site) (a : Inspection) (h : Memory) :
    store (check i site a) h = (IteratorProps.check h i site a).map fun _ => h := by
  rw [check,IteratorProps.check,store_read,store_fetch]
  cases IteratorProps.dataRead h i a.part.key with
  | none => rfl
  | some raw =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_fetch]
    cases IteratorProps.project site a.typeOf raw with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases decide (v = .primitive a.expected) <;> rfl

def claims (i : ObjectId) (site : Site) : List Inspection → Code Memory Unit
  | [] => .done ()
  | a :: rest => (check i site a).bind fun _ => claims i site rest

theorem claims_eq (i : ObjectId) (site : Site) (xs : List Inspection) (h : Memory) :
    result (claims i site xs) h =
      guard (xs.all fun a => (IteratorProps.check h i site a).isSome) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [claims,step,check_eq,List.all_cons]
    cases IteratorProps.check h i site a with
    | none => rfl
    | some u => exact ih

def inspect (site : Site) (xs : List Inspection) : Code Memory Unit :=
  (record site).bind fun i => claims i site xs

theorem inspect_eq (site : Site) (xs : List Inspection) :
    result (inspect site xs) (realm false) = IteratorProps.inspect site xs := by
  rw [inspect,IteratorReceipt.bind,record_eq,IteratorProps.inspect]
  cases IteratorProps.record (realm false) site with
  | none => rfl
  | some pair =>
    obtain ⟨i,h⟩ := pair
    exact claims_eq _ _ _ _

end JsProof.JSCert.Registered.IteratorClients
