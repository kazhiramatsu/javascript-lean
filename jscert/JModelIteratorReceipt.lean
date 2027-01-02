import JModelAsyncMachine
import FlowLinearChange
import FlowLinearIsolate

/-!
A runtime inspection returns a value while keeping the final heap for subsequent operations. Forgetting that heap is confined to observations returning only a value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorReceipt
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

variable {S A B : Type}

def result (p : Code S A) (s : S) := (effect p s).map Prod.fst

theorem result_iff {p : Code S A} {s : S} {a : A} :
    result p s = some a ↔ ∃ t, Ends p s a t := by
  rw [result]
  constructor
  · cases h : effect p s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨v,t⟩ := pair
      intro ok
      cases ok
      exact ⟨t,Flow.Linear.trace_iff.mpr h⟩
  · rintro ⟨_,ran⟩
    rw [Flow.Linear.trace_iff.mp ran]
    rfl

theorem saved (p : Code S Unit) (s : S) :
    result p s = (store p s).map fun _ => () := by
  rw [result,store_effect]
  cases store p s <;> rfl

theorem bind (p : Code S A) (k : A → Code S B) (s : S) :
    result (p.bind k) s = (effect p s >>= fun r => result (k r.1) r.2) := by
  rw [result,Flow.Linear.sequence]
  cases effect p s <;> rfl

theorem step (p : Code S Unit) (k : Code S A) (s : S) :
    result (p.bind fun _ => k) s = (store p s >>= result k) := by
  rw [result,Flow.Linear.resume]
  cases store p s <;> rfl

theorem load (k : S → Code S A) (s : S) : result (.read k) s = result (k s) s := rfl

theorem replace (k : Code S A) (s t : S) : result (.write t k) s = result k t := rfl

theorem pull (r : Option A) (k : A → Code S B) (s : S) :
    result (fetch r k) s = (r >>= fun a => result (k a) s) := by cases r <;> rfl

theorem guardStep (ok : Bool) (k : Code S A) (s : S) :
    result (insist ok k) s = ((guard ok : Option Unit) >>= fun _ => result k s) := by
  cases ok <;> rfl

theorem require (ok : Bool) (s : S) :
    result (insist ok (.done ())) s = guard ok := by cases ok <;> rfl

theorem then_eq {p : Code S Unit} {k : Code S A} {s t : S} {a : A} :
    Ends (p.bind fun _ => k) s a t ↔ ∃ u, store p s = some u ∧ Ends k u a t := by
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,_,head,tail⟩
    exact ⟨_,store_iff.mp (relation.mp head),tail⟩
  · rintro ⟨_,head,tail⟩
    exact ⟨(),_,relation.mpr (store_iff.mpr head),tail⟩

end JsProof.JSCert.Registered.IteratorReceipt
