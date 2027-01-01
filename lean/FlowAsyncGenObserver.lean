import FlowAsyncGenPromise

/-! Observer failures reject the observer promise. The final $DONE
    reaction instead reports and settles its own successor promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def check (id : Nat) (ok : Bool) : Action :=
  .read fun w => .write (w.check ok)
    (if ok then settle id Async.unitResult else reject id .testError)

theorem check_exact (id : Nat) (ok : Bool) :
    Exact (check id ok) s (AsyncGen.observeCheck s id ok) := by
  apply Exact.read
  apply Exact.write
  cases ok
  · exact reject_exact _ _
  · exact settle_exact _ _

def report (id : Nat) (v : Async.Value) : Action :=
  .read fun w => .write (w.report v) (settle id Async.unitResult)

theorem report_exact (id : Nat) (v : Async.Value) :
    Exact (report id v) s ((s.report v).settle id Async.unitResult) :=
  Exact.read (Exact.write (settle_exact _ _))

def observe (id : Nat) : Observer → Async.Outcome → Action
  | .count n, .fulfilled _ => .read fun w => check id (w.count == n)
  | .count _, .rejected reason => report id reason
  | .rejects _, .fulfilled _ => reject id .testError
  | .rejects expected, .rejected reason =>
    .read fun w => choose (w.fault reason) fun actual => check id (expected == actual)
  | .rejectsAfter _ _ msg, .fulfilled _ => report id (.scalar (.text msg))
  | .rejectsAfter n expected _, .rejected reason => .read fun w =>
    if w.count != n then .write (w.check false) (reject id .testError)
    else choose (w.fault reason) fun actual => .write (w.check true) (check id (expected == actual))
  | .closed expected, .fulfilled _ => .read fun w => choose w.cursor fun cursor =>
    let (done,after) := cursor.next
    .write {w with cursor := some after} (check id (expected == done))
  | .closed _, .rejected reason => settle id (.rejected reason)

theorem observe_exact (id : Nat) (o : Observer) (out : Async.Outcome) :
    Exact (observe id o out) s (AsyncGen.observe s id o out) := by
  cases o <;> cases out <;> rw [observe,AsyncGen.observe]
  · exact Exact.read (check_exact _ _)
  · exact report_exact _ _
  · exact reject_exact _ _
  · exact Exact.read (Exact.choose _ fun _ => check_exact _ _)
  · exact report_exact _ _
  · apply Exact.read
    split
    · exact Exact.write (reject_exact _ _)
    · exact Exact.choose _ fun _ => Exact.write (check_exact _ _)
  · exact Exact.read (Exact.choose _ fun _ => Exact.write (check_exact _ _))
  · exact settle_exact _ _

end JsProof.Test262.AsyncGenComposition
