import JModelIteratorConcatSession

/-!
Repeated operations share their current heap, even across a split between two tests. A request continuation receives the post-state together with the exact returned value or failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatClient
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)

variable {A : Type}

def each (act : A → Code Memory Unit) : List A → Code Memory Unit
  | [] => .done ()
  | x :: xs => (act x).bind fun _ => each act xs

theorem each_eq {act : A → Code Memory Unit} {f : Memory → A → Option Memory}
    (step : ∀ x h, store (act x) h = f h x) (xs : List A) (h : Memory) :
    store (each act xs) h = IteratorFrom.each f h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [each,store_then,step,IteratorFrom.each]
    apply continue_eq
    exact ih

theorem each_append {act : A → Code Memory Unit} {xs ys : List A} {h z : Memory} :
    Ends (each act (xs ++ ys)) h () z ↔
      ∃ u, Ends (each act xs) h () u ∧ Ends (each act ys) u () z := by
  induction xs generalizing h with
  | nil =>
    constructor
    · exact fun ran => ⟨h,relation.mpr .done,ran⟩
    · rintro ⟨u,before,ran⟩
      have one := relation.mp before
      cases one
      exact ran
  | cons x xs ih =>
    rw [List.cons_append,each,IteratorReceipt.then_eq]
    constructor
    · rintro ⟨t,one,tail⟩
      obtain ⟨u,left,right⟩ := ih.mp tail
      exact ⟨u,IteratorReceipt.then_eq.mpr ⟨t,one,left⟩,right⟩
    · rintro ⟨u,left,right⟩
      obtain ⟨t,one,rest⟩ := IteratorReceipt.then_eq.mp left
      exact ⟨t,one,ih.mpr ⟨u,rest,right⟩⟩

theorem store_ask (a : Actions) (s : Session) (q : Request)
    (k : Session × Objects.Completion V → Code Memory Unit) (h : Memory) :
    store ((ask a s q).bind k) h = (IteratorConcat.ask a s h q >>= fun p =>
      store (k (p.1,p.2.1)) p.2.2) := by
  rw [store_bind,ask_eq]
  cases IteratorConcat.ask a s h q <;> rfl

theorem effect_ask (a : Actions) (s : Session) (q : Request)
    (k : Session × Objects.Completion V → Code Memory A) (h : Memory) :
    effect ((ask a s q).bind k) h = (IteratorConcat.ask a s h q >>= fun p =>
      effect (k (p.1,p.2.1)) p.2.2) := by
  rw [sequence,ask_eq]
  cases IteratorConcat.ask a s h q <;> rfl

end JsProof.JSCert.Registered.ConcatClient
