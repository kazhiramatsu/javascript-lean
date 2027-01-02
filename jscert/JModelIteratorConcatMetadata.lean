import JModelIteratorConcatSession
import JModelIteratorPropsMetadata
import Test262IteratorConcatMeta

/-!
Metadata runs the destructive descriptor checks on a private copy, as in the source harness. A completed probe leaves the observation realm unchanged while retaining a witness to the probe heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatMetadata
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session concatId installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatMeta (entry initial inspected tagOps linked)
open IteratorInner.ValuesPath (beginAt actions)
open IteratorTrace (Cell valuesFn)
open IteratorFrom (ObjectResult func)
open IteratorInner (mapActions extend)
open GeneratorMeta (ascii key Probe)
open IteratorPlan (iterCtor)
open IteratorShape (functionProto)
open ConcatClient (begin begin_eq)

def metadata (field : Option Values.Text) (q : Probe) : Code Memory Unit :=
  .read fun h => insist (installed h) <|
    (isolate h (IteratorClients.verify (inspected field).1 (inspected field).2 q)).bind
      fun _ => .done ()

theorem metadata_eq (field : Option Values.Text) (q : Probe) :
    store (metadata field q) initial = IteratorConcatMeta.metadata field q := by
  rw [metadata,store_read,store_test,IteratorConcatMeta.metadata]
  apply continue_eq
  rintro ⟨⟩
  cases inspected field with
  | mk i k =>
    dsimp only
    rw [store_bind,isolate_eq,← IteratorClients.verify_eq,IteratorReceipt.result]
    cases effect (IteratorClients.verify i k q) initial <;> rfl

theorem privately {field : Option Values.Text} {q : Probe} {h t : Memory}
    (ran : Ends (metadata field q) h () t) :
    h = t ∧ ∃ u, Ends (IteratorClients.verify (inspected field).1 (inspected field).2 q) h () u := by
  rw [metadata,relation,Flow.Runs.read_iff] at ran
  obtain ⟨_,accepted⟩ := AsyncMachine.checked.mp (relation.mpr ran)
  obtain ⟨⟨⟨⟩,u⟩,_,probe,last⟩ := AsyncMachine.bind.mp accepted
  obtain ⟨done,rfl⟩ := Flow.Linear.isolate_trace.mp probe
  cases relation.mp last
  exact ⟨rfl,u,done⟩

def prototype : Code Memory Unit :=
  .read fun h => insist (installed h) <|
    fetch (IteratorProps.parentOf h concatId) fun p => insist (p == functionProto) (.done ())

theorem prototype_eq : store prototype initial = IteratorConcatMeta.prototype := by
  rw [prototype,store_read,store_test,IteratorConcatMeta.prototype]
  apply continue_eq
  rintro ⟨⟩
  rw [store_fetch]
  apply continue_eq
  intro p
  rw [store_test]
  rfl

def nonConstructor : Code Memory Unit :=
  .read fun h => insist (installed h) <|
    insist (!Constructors.isConstructor (.method entry)) (.done ())

theorem constructor_eq : store nonConstructor initial = IteratorConcatMeta.constructor := by
  rw [nonConstructor,store_read,store_test,store_test,IteratorConcatMeta.constructor]
  rfl

def typeOf (d : Values.Datum) : Code Memory Unit :=
  .read fun h => insist (installed h) <|
    fetch (h.node concatId) fun _ => insist (decide (d = .text (ascii "function"))) (.done ())

theorem type_eq (d : Values.Datum) : store (typeOf d) initial = IteratorConcatMeta.typeOf d := by
  rw [typeOf,store_read,store_test,IteratorConcatMeta.typeOf]
  apply continue_eq
  rintro ⟨⟩
  rw [store_fetch,store_test]
  rfl

end JsProof.JSCert.Registered.ConcatMetadata
