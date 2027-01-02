import JModelAsyncWaitBytes
import JModelAsyncWaitSend
import FlowLinearComponent
import Test262AsyncAtomicBoundary

/-!
Ordinary byte operations and await operations share a product
state. The same byte store survives a resume and a memory access
cannot change the worker's promise ledger.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitFields
open Test262
open Flow.Linear (Code machine projection lift_iff)
open Objects.DataViews (Bytes)
open AsyncAtomicAgent (Ledger)
abbrev World := Bytes × Ledger
def bytes := projection (Prod.fst : World → Bytes) (fun x b => (b,x.2))
  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
def ledger := projection (Prod.snd : World → Ledger) (fun x l => (x.1,l))
  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

variable {h k : Bytes} {s t : Ledger} {A : Type} {x : A}

theorem byte_run {c : Code Bytes A} (ok : Flow.Runs machine c h x k) (s : Ledger) :
    Flow.Runs machine (bytes.lift id c) (h,s) x (k,s) :=
  (lift_iff bytes).mpr ⟨ok,rfl⟩

theorem ledger_run {c : Code Ledger A} (ok : Flow.Runs machine c s x t) (h : Bytes) :
    Flow.Runs machine (ledger.lift id c) (h,s) x (h,t) :=
  (lift_iff ledger).mpr ⟨ok,rfl⟩

theorem byte_frame {c : Code Bytes A} (ok : Flow.Runs machine (bytes.lift id c) (h,s) x (k,t)) :
    Flow.Runs machine c h x k ∧ s = t := by
  obtain ⟨ran,same⟩ := (lift_iff bytes).mp ok
  exact ⟨ran,congrArg Prod.snd same⟩

theorem ledger_frame {c : Code Ledger A} (ok : Flow.Runs machine (ledger.lift id c) (h,s) x (k,t)) :
    Flow.Runs machine c s x t ∧ h = k := by
  obtain ⟨ran,same⟩ := (lift_iff ledger).mp ok
  exact ⟨ran,congrArg Prod.fst same⟩

end JsProof.JSCert.Registered.AsyncWaitFields
