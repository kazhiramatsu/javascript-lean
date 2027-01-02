import JModelIteratorFromTarget

/-!
Check the result of a missing return method through separate own-property and ordinary reads. Conversion of an already iterable generator must retain its prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

open IteratorFrom (ObjectResult)

def returns (expected : ObjectResult) : Code Memory Unit :=
  (allocate IteratorFrom.object).bind fun i => (make {} (.object i)).bind fun w =>
    (request {} w .leave []).bind fun
      | .object id => .read fun z =>
        fetch (z.node id) fun o =>
          insist (o.own valueKey).isSome <|
          insist (decide (staticRead z id valueKey = some (.primitive expected.value))) <|
          insist (decide (staticRead z id doneKey = some (flag expected.done))) (.done ())
      | _ => .blocked "missing iterator result object"

theorem returns_eq (expected : ObjectResult) :
    store (returns expected) initial = IteratorFrom.returns expected := by
  rw [returns,store_bind,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,make_eq,IteratorFrom.returns]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [store_bind,request_eq]
  apply continue_eq
  rintro ⟨v,z⟩
  cases v with
  | object id =>
    dsimp only
    rw [store_read,store_fetch]
    apply continue_eq
    intro o
    rw [store_test,store_test,store_test]
    rfl
  | _ => rfl

theorem missing {expected : ObjectResult} {z : Memory} (ran : Ends (returns expected) initial () z) :
    ∃ w t i o, Ends (request {} w .leave []) t (.object i) z ∧ z.node i = some o ∧
      (o.own valueKey).isSome = true ∧
      Get (IteratorFrom.call {}) z i valueKey (.object i) z.nodes.length (.normal (.primitive expected.value),z) ∧
      Get (IteratorFrom.call {}) z i doneKey (.object i) z.nodes.length (.normal (flag expected.done),z) := by
  rw [relation,store_iff,returns_eq] at ran
  obtain ⟨w,t,i,o,done,found,own,reads⟩ := IteratorFrom.missing_result ran
  refine ⟨w,t,i,o,?_,found,own,reads⟩
  rw [relation,Flow.Linear.runs_iff,request_eq]
  exact done

def existing (env : IteratorFrom.Env) (g : Source) : Code Memory Unit :=
  (instantiate g).bind fun
    | .object i => .read fun c =>
      fetch (c.node i) fun first =>
        (instantiate g).bind fun gen =>
          (make env gen).bind fun result => .read fun z =>
            fetch (z.node result.id) fun last =>
              insist (decide (last.prototype = first.prototype)) (.done ())
    | _ => .blocked "expected generator object"

theorem existing_eq (env : IteratorFrom.Env) (g : Source) (b : Memory) :
    store (existing env g) b = (do
      let (.object i,c) ← IteratorStream.instantiate b g | none
      let first ← c.node i
      let (gen,d) ← IteratorStream.instantiate c g
      let (passed,z) ← IteratorFrom.make env d gen
      let last ← z.node passed.id
      guard (decide (last.prototype = first.prototype))
      return z) := by
  rw [existing,store_bind,instantiate_eq]
  apply continue_eq
  rintro ⟨v,c⟩
  cases v with
  | object i =>
    dsimp only
    rw [store_read,store_fetch]
    apply continue_eq
    intro first
    rw [store_bind,instantiate_eq]
    apply continue_eq
    rintro ⟨gen,d⟩
    rw [store_bind,make_eq]
    apply continue_eq
    rintro ⟨passed,z⟩
    rw [store_read,store_fetch]
    apply continue_eq
    intro last
    rw [store_test]
    rfl
  | _ => rfl

end JsProof.JSCert.Registered.FromClient
