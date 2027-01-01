import FlowAsyncElementsReact

/-! Inspection, followed on success by a separate allocation,
    settlement with undefined, and scheduling of the thenable job. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job Ledger undef)

def update (s : World) (p : Ledger) := {s with ledger := p}

def record (op : Ledger → Option Ledger) (next : Code Unit) : Code Unit :=
  .read fun s => expect (op s.ledger) fun p => .write (update s p) next

def allocate (next : Code Unit) : Code Unit :=
  .read fun s => .write (update s s.ledger.alloc) next

variable {m : System} {s : World} {code : Code Unit}

theorem Completes.record (op : Ledger → Option Ledger) {rest : Ledger → Option World}
    (ok : ∀ p, Completes m code (update s p) (rest p)) :
    Completes m (record op code) s (op s.ledger >>= rest) := by
  apply Completes.read
  apply Completes.expect
  exact fun p => Completes.write (ok p)

theorem Completes.allocate {result : Option World}
    (ok : Completes m code (update s s.ledger.alloc) result) :
    Completes m (allocate code) s result :=
  Completes.read (Completes.write ok)

def adopt : Code Unit :=
  .read fun s =>
    let cap := s.ledger.fresh
    allocate <| record (fun p => p.settle cap undef) <|
      .read fun u => .write (update u (AsyncElements.defer u.ledger cap)) (.done ())

theorem adopt_exact (w : World) (h : Store) :
    Completes m adopt {w with heap := h} (AsyncElements.beginAdoption w h) := by
  apply Completes.read
  apply Completes.allocate
  rw [AsyncElements.beginAdoption]
  apply Completes.record
  intro p
  exact Completes.read Completes.stop

def checkResult (sig : Signal) (value : Datum) : Code Unit :=
  if Harness.same value sig.expected then
    (classes.lift id sig.callback.code).bind fun _ => adopt
  else .blocked "unexpected fulfilled value"

theorem result_exact (fit : classes.Fits machine m) (sig : Signal) (value : Datum) :
    Completes m (checkResult sig value) s
      (sig.act value s.heap >>= AsyncElements.beginAdoption s) := by
  unfold checkResult Signal.act AsyncElements.inspect
  split
  · exact Completes.classCall fit (callback_iff _ _) (adopt_exact s)
  · exact Completes.blocked

def inspectJob (sig : Signal) (r : Async.Outcome) : Code Unit :=
  .read fun s => expect (AsyncElements.operand s.iterator r) (checkResult sig)

theorem inspect_exact (fit : classes.Fits machine m) (sig : Signal) (r : Async.Outcome) :
    Completes m (inspectJob sig r) s (AsyncElements.consume sig.act s .inspect r) := by
  apply Completes.read
  rw [AsyncElements.consume]
  apply Completes.expect
  exact result_exact fit sig

end JsProof.Test262.AsyncElementsComposition
