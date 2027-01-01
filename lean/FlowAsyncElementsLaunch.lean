import FlowAsyncElementsQueue

/-! Reserve capabilities 0, 1, 2 separately. An async generator first
    awaits a fourth capability. Both subscriptions target the original
    entry and the result of its first reaction respectively. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job Return Ledger)
variable {m : System} {s : World}

def initial : World := ⟨{},empty,empty,none,false⟩

def subscribe : Code Unit :=
  record (fun p => p.subscribe 0 .inspect) <|
    record (fun p => p.subscribe 1 .report) (.done ())

def startEntry (gen : Bool) (x : Datum) : Code Unit :=
  if gen then .read fun w =>
    let id := w.ledger.fresh
    allocate <| record (fun p => p.settle id (.fulfilled (.scalar x))) <|
      record (fun p => p.subscribe id .awaitReturn) subscribe
  else record (fun p => p.settle 0 (.fulfilled (.scalar x))) subscribe

def launch (gen : Bool) (r : Return) : Code Unit :=
  .write ⟨{},r.now,r.whenReady,none,false⟩ <|
    allocate <| allocate <| allocate <| startEntry gen r.value

theorem launch_exact (gen : Bool) (r : Return) :
    Completes m (launch gen r) s (AsyncElements.launch gen r.value r.now r.whenReady) := by
  apply Completes.write
  apply Completes.allocate
  apply Completes.allocate
  apply Completes.allocate
  cases gen with
  | false =>
    rw [startEntry,ite_eq_right Bool.false_ne_true]
    iterate 3 (apply Completes.read; apply Completes.write)
    exact Completes.done
  | true =>
    rw [startEntry,ite_eq_left rfl]
    apply Completes.read
    apply Completes.allocate
    iterate 4 (apply Completes.read; apply Completes.write)
    exact Completes.done

end JsProof.Test262.AsyncElementsComposition
