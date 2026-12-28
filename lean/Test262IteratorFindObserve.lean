import Test262IteratorFindCalls

/-!
Compare values and identities after the scan. A stored arguments
object is read from its source-level position in the log. Abrupt
outcomes distinguish pre-callback TypeError from the callback's fresh
Test262Error, and preserve the actual event list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall)
open IteratorCells.Id (source control global mapFn)
open IteratorCells (plain literal realm bad)
open IteratorMutate (setValue put)
open ArrayCallback (Invocation Trail)


def Report.accept (h : Memory) (r : Report) : Bool :=
  match Indexed.read h control (indexKey r.position) with
  | some (.object i) =>
    decide (Indexed.read h i (indexKey 0) = some (.primitive r.element) ∧
      Indexed.read h i (indexKey 1) = some (.primitive r.index) ∧
      Indexed.read h i (indexKey 2) = some (.object source) ∧
      Indexed.read h i lengthKey = some (.primitive r.arity))
  | _ => false

def normal (h : Memory) (result : V) : Task → Bool
  | .empty called final =>
    decide (Indexed.read h global calledKey = some (.primitive called) ∧ result = .primitive final)
  | .arguments _ _ len reports => IteratorCells.sameLength h control len && reports.all (Report.accept h)
  | .receiver _ _ _ expected => decide (Indexed.read h global resultKey = some expected.value)
  | .edit _ _ len xs => IteratorCells.sameLength h control len && xs.all (IteratorCells.sameAt h control)
  | .maximum _ expected count =>
    IteratorCells.sameLength h control count && IteratorCells.sameAt h control (0,expected)
  | _ => false

def observed (out : Trail State) (task : Task) : Bool :=
  match out.result with
  | .normal v => normal out.heap v task
  | .typeError =>
    match task with
    | .invalid .. | .symbol .. => out.events.isEmpty
    | _ => false
  | .throwValue (.object i) =>
    match task with
    | .failed _ => decide (out.heap.extra.error = some i ∧ out.events.length = 1 ∧
        out.heap.node i = some {prototype:=some IteratorCells.Id.errorProto})
    | _ => false
  | .throwValue _ => false

def Case.check (m : Bool) (c : Case) : Bool :=
  (c.run m).any (fun out => !out.heap.extra.bad && observed out c.task)

structure Checked (m : Bool) (c : Case) (out : Trail State) : Prop where
  visits : ArrayCallback.Executes (ops m c.task) c.task.initial c.request out
  bounded : out.events.length ≤ 10
  available : out.heap.extra.bad = false
  matchesSource : observed out c.task = true

variable {m : Bool} {c : Case} {out : Trail State}

theorem Report.correct {r h} (ok : Report.accept h r = true) :
    ∃ i, Indexed.read h control (indexKey r.position) = some (.object i) ∧
      Indexed.read h i (indexKey 0) = some (.primitive r.element) ∧
      Indexed.read h i (indexKey 1) = some (.primitive r.index) ∧
      Indexed.read h i (indexKey 2) = some (.object source) ∧
      Indexed.read h i lengthKey = some (.primitive r.arity) := by
  unfold Report.accept at ok
  cases read : Indexed.read h control (indexKey r.position) with
  | none => rw [read] at ok;cases ok
  | some v =>
    cases v with
    | object i => rw [read] at ok;exact ⟨i,rfl,of_decide_eq_true ok⟩
    | _ => rw [read] at ok;cases ok

theorem case_iff :
    c.check m = true ↔ ∃ out, Checked m c out := by
  rw [Case.check]
  constructor
  · intro ok
    cases ran : c.run m with
    | none => rw [ran] at ok;cases ok
    | some out =>
      rw [ran] at ok
      have pair : (!out.heap.extra.bad && observed out c.task) = true := ok
      rw [Bool.and_eq_true,Bool.not_eq_true'] at pair
      obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
      exact ⟨out,exec,bound,pair.1,pair.2⟩
  · rintro ⟨out,proof⟩
    rw [Case.run,ArrayCallback.run_iff.mpr ⟨proof.visits,proof.bounded⟩]
    change (!out.heap.extra.bad && observed out c.task) = true
    rw [proof.available,proof.matchesSource];rfl

theorem Checked.unique {other} (a : Checked m c out) (b : Checked m c other) : out = other :=
  a.visits.deterministic b.visits

theorem Checked.agrees (a : Checked m c out) (fuel : Nat) (room : 10 ≤ fuel) :
    ArrayCallback.run (ops m c.task) c.task.initial c.request fuel = some out :=
  ArrayCallback.run_iff.mpr ⟨a.visits,Nat.le_trans a.bounded room⟩
end JsProof.Test262.IteratorFind
