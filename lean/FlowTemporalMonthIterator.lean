import FlowTemporalMonthEntries

/-!
Open the array iterator and resolve next. Each pull uses Indexed.next on
the current heap, carries the actual cursor, and examines done before value.
The final pull reads only done. No synthetic return is invoked on exhaustion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalMonth
open GeneratorMeta (V key str ascii)
open ArrayCallback (indexValue)
open TopLevel (Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z h : World S} {r : TemporalMonth.Realm} {p : TemporalMonth.Program}
  {strict era : Bool} {sys : Machine S} {row : Row} {i j k n m y a b tab : Nat}
  {ref : Option ObjectId} {e f d : Env} {o : Object} {x v : V}
variable {call : Calls S} {global : Object}
open Assign (indexKey)
variable {right left : V}
variable {tables : Tables}
open Iteration (Indexed.Cursor)
open Objects.Iteration Objects.Assignment


def openIterator (r : TemporalMonth.Realm) (i : ObjectId) : Code S ObjectId :=
  seq (checkAt 2 i (.symbol 2) (.object r.values)) <|
    (TemporalWorld.allocate (iter r)).bind fun j =>
      seq (checkAt 2 j (key "next") (.object r.next)) (.done j)

theorem open_iff : Trace (openIterator r i) w j t ↔ Opened r w i j t := by
  rw [openIterator,trace_iff,seq_iff]
  constructor
  · rintro ⟨_,read,tail⟩
    obtain ⟨get,rfl⟩ := checkAt_iff.mp read
    obtain ⟨_,_,made,rest⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := TemporalWorld.allocate_iff.mp made
    obtain ⟨_,step,done⟩ := seq_iff.mp rest
    obtain ⟨got,rfl⟩ := checkAt_iff.mp step
    cases done
    exact ⟨get,rfl,rfl,got⟩
  · rintro ⟨read,rfl,rfl,step⟩
    exact ⟨_,checkAt_iff.mpr ⟨read,rfl⟩,Flow.Runs.bind_iff.mpr
      ⟨_,_,TemporalWorld.allocate_iff.mpr ⟨rfl,rfl⟩,
        seq_iff.mpr ⟨_,checkAt_iff.mpr ⟨step,rfl⟩,.done⟩⟩⟩

def advance (r : TemporalMonth.Realm) (i k : Nat) : Code S (ObjectId × Indexed.Cursor) :=
  .action (fun w => do
    let (j,u) ← Indexed.next (Indexed.plain (position r)) (running w i k)
    return ((j,u.cursor),{w.push {} none with heap := u.heap})) "month iterator advance failed"

theorem advance_run {done : Bool} {cursor : Indexed.Cursor}
    (step : Indexed.Step (Indexed.plain (position r)) (running w i k)
      (w.heap.nodes.length,⟨(pushResult r w v done).heap,cursor⟩)) :
    Trace (advance r i k) w (w.heap.nodes.length,cursor) (pushResult r w v done) := by
  rw [advance,trace_iff,Flow.Runs.action_iff,Indexed.step_iff.mpr step]
  rfl

def checkDone (j : ObjectId) (answer : Bool) : Code S Unit :=
  .read fun t =>
    ensure (decide (Indexed.read t.heap j IteratorResult.doneKey = some (.primitive (.flag answer))))

theorem check_done {done : Bool}
    (ok : Indexed.read w.heap j IteratorResult.doneKey = some (.primitive (.flag done))) :
    Trace (checkDone j done) w () w := by
  rw [checkDone,trace_iff,Flow.Runs.read_iff,ensure_iff,decide_eq_true_eq]
  exact ⟨ok,rfl⟩

def takeValue (r : TemporalMonth.Realm) (i k : Nat) : Code S V :=
  (advance r i k).bind fun result =>
    seq (ensure (decide (result.2.source = some i ∧ result.2.index = k+1))) <|
      seq (checkDone result.1 false) <|
        .read fun t => pick (Indexed.read t.heap result.1 IteratorResult.valueKey)

theorem take_run (req : Request r i k w v (pushResult r w v false)) :
    Trace (takeValue r i k) w v (pushResult r w v false) := by
  refine bind_iff.mpr ⟨(_,⟨some i,.value,k+1⟩),_,advance_run (v:=v) (done:=false) req.1,?_⟩
  exact trace_iff.mpr (test_step.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,seq_iff.mpr
    ⟨_,trace_iff.mp (check_done req.2.1),Flow.Runs.read_iff.mpr (pick_iff.mpr ⟨req.2.2.1,rfl⟩)⟩⟩)

def finish (r : TemporalMonth.Realm) (i : ObjectId) : Code S Unit :=
  (advance r i 2).bind fun result =>
    seq (ensure result.2.source.isNone) (checkDone result.1 true)

theorem finish_run (endStep : Exhausted r i w (pushResult r w .undef true)) :
    Trace (finish r i) w () (pushResult r w .undef true) :=
  bind_iff.mpr ⟨(_,⟨none,.value,2⟩),_,advance_run (v:=.undef) (done:=true) endStep.1,
    trace_iff.mpr (test_step.mpr ⟨rfl,trace_iff.mp (check_done endStep.2.1)⟩)⟩

end JsProof.Test262.TemporalMonthComposition
