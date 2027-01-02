import JModelAsyncWaitIndex

/-!
Wait conversion, comparison and resumption run on a ledger disjoint
from the byte state. Iterate the actual generator list, forwarding one
result at a time into the private array to be joined by the worker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitIteration
open Test262 Test262.AsyncAtomicBoundary
open AtomicViews (Generator)
open AtomicImmediate (Timeout Answer)
open Objects.DataViews (Bytes)
open AsyncAtomicAgent (Ledger)
open AsyncAtomicFast (BeforeSend)
open AsyncWaitFields (World ledger ledger_run byte_run)
open Flow.Linear (Code machine fetch)
open AsyncWaitInput (fetch_iff)
open Values (Text)
variable {big little : Bool} {gs : List Generator} {h k : Bytes}
  {s t : Ledger} {x observed : Int} {timeout : Timeout} {a : Answer} {xs : List Text}

def resume (big : Bool) (x : Int) (timeout : Timeout) (observed : Int) : Code Ledger Text :=
  fetch (AtomicCell.integer (TypedArrayResize.format (element big)) (literal big x)) fun n =>
    fetch (AtomicImmediate.coerce {} timeout) fun (_,delay) =>
      fetch (AtomicImmediate.choose (expect big n) observed delay) fun answer =>
        (AsyncWaitSend.before (awaited answer)).bind fun _ => .done answer.string

theorem answer (returned : wait big (literal big x) timeout observed = some a)
    (sent : BeforeSend s (awaited a) t) :
    Flow.Runs machine (resume big x timeout observed) s a.string t := by
  obtain ⟨_,_,_,conv,time,choice⟩ := wait_iff.mp returned
  exact fetch_iff.mpr ⟨_,conv,fetch_iff.mpr ⟨_,time,fetch_iff.mpr
    ⟨_,AtomicImmediate.choose_iff.mpr choice,
      AsyncWaitEnroll.step_iff.mpr ⟨t,AsyncWaitSend.projected sent,.done⟩⟩⟩⟩

def collect (big little : Bool) : List Generator → Code World (List Text)
  | [] => .done []
  | g :: rest =>
    (AsyncWaitFields.bytes.lift id (AsyncWaitIndex.cycle big little g)).bind fun _ =>
      (ledger.lift id (resume big 0 .omitted 37)).bind fun text =>
        (collect big little rest).bind fun tail => .done (text :: tail)

theorem projected (iter : Iteration big little gs h s xs k t) :
    Flow.Runs machine (collect big little gs) (h,s) xs (k,t) := by
  induction iter with
  | empty => exact .done
  | more _ _ _ mem wait sent _ ih =>
    exact AsyncWaitEnroll.step_iff.mpr ⟨_,byte_run (AsyncWaitIndex.cycle_iff.mpr mem) _,
      Flow.Runs.bind_iff.mpr ⟨_,_,ledger_run (answer wait sent) _,
        Flow.Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩⟩

end JsProof.JSCert.Registered.AsyncWaitIteration
