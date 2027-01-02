import JModelIteratorFinalLeave

/-!
Result observations retain only an identity at save time. The two fields are read later on the heap left by all intervening requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorFinalizers
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorRelease (Spec Finalizer Reading Event Block countKey)
open IteratorPlan (Apply)
open IteratorObserved (Field Fields Received Failed Created)
open IteratorClosure (on closedKey)
open ArrayCallback (indexValue)
variable {f : Finalizer} {a : Apply} {b : Block} {spec : Spec} {c j : ObjectId}
  {q : Request} {fixed : Bool} {reading : Reading} {e : Event} {events : List Event}
  {s u z : IteratorRelease.State} {p : IteratorRelease.Program}
open IteratorRelease (Executed)
open IteratorObserved (received failed result_iff)

def Edge (fixed : Bool) (ops : Hooks Cell) (i j : ObjectId) (s : IteratorRelease.State)
    (e : Event) (z : IteratorRelease.State) : Prop :=
  match e with
  | .request q _ save => ∃ k t, Received fixed ops s.heap j q (.normal (.object k),t) ∧
      z = ⟨t,if save then some k else s.saved⟩
  | .error custom => ∃ out, Received fixed ops s.heap j .next out ∧
      Failed fixed ops.call custom out ∧ z = {s with heap := out.2}
  | .result v => ∃ k, s.saved = some k ∧ Fields fixed s.heap k v ∧ z = s
  | .field r => Read fixed s.heap i r ∧ z = s

theorem edge_iff : Edge false ops i j s e z ↔ Executed ops i j s e z := by
  constructor
  · intro ran
    cases e with
    | request q arg save =>
      obtain ⟨k,t,called,rfl⟩ := ran
      exact .request (received.mp called)
    | error custom =>
      obtain ⟨out,called,seen,rfl⟩ := ran
      exact .error (received.mp called) (failed.mp seen)
    | result v =>
      obtain ⟨k,was,seen,rfl⟩ := ran
      exact .result was (result_iff.mp seen)
    | field r =>
      obtain ⟨seen,rfl⟩ := ran
      exact .field (read_iff.mp seen)
  · intro ran
    cases ran with
    | request called => exact ⟨_,_,received.mpr called,rfl⟩
    | error called seen => exact ⟨_,received.mpr called,failed.mpr seen,rfl⟩
    | result was seen => exact ⟨_,was,result_iff.mpr seen,rfl⟩
    | field seen => exact ⟨read_iff.mpr seen,rfl⟩

theorem project (ok : Edge true ops i j s e z) : Edge false ops i j s e z := by
  cases e with
  | request q arg save =>
    obtain ⟨k,t,called,last⟩ := ok
    exact ⟨k,t,IteratorObserved.asked called,last⟩
  | error custom =>
    obtain ⟨out,called,seen,last⟩ := ok
    exact ⟨out,IteratorObserved.asked called,IteratorObserved.failure seen,last⟩
  | result v =>
    obtain ⟨k,was,seen,last⟩ := ok
    exact ⟨k,was,IteratorObserved.fields seen,last⟩
  | field r =>
    obtain ⟨seen,last⟩ := ok
    exact ⟨fun op => IteratorObserved.weaken (seen op),last⟩

theorem ignored {arg save} : Edge fixed ops i j s (.request q arg save) z ↔
    Edge fixed ops i j s (.request q none save) z := Iff.rfl

theorem saved {arg} :
    Edge fixed ops i j s (.request q arg true) z ↔
      ∃ k, z.saved = some k ∧ Received fixed ops s.heap j q (.normal (.object k),z.heap) := by
  constructor
  · rintro ⟨k,t,ran,rfl⟩
    exact ⟨k,rfl,ran⟩
  · rintro ⟨k,seen,ran⟩
    cases z
    cases seen
    exact ⟨k,_,ran,rfl⟩

theorem missing_value :
    ∃ s : IteratorRelease.State, Edge false ops i j s (.result ⟨true,.undef⟩) s ∧
      ¬Edge true ops i j s (.result ⟨true,.undef⟩) s := by
  refine ⟨⟨IteratorObserved.Missing.box,some 0⟩,
    ⟨0,rfl,IteratorObserved.Missing.ordinary,rfl⟩,?_⟩
  rintro ⟨k,was,seen,_⟩
  cases was
  exact IteratorObserved.Missing.missing seen

end JsProof.JSCert.Registered.IteratorFinalizers
