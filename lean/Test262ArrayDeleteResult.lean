import Test262ArrayDeleteCall
import ObjectArrayHoles

/-!
A TypeError assertion is verified through an ordinary ready loop and
an all-miss trace. An early preparation failure or an exception thrown
by the callback cannot satisfy the assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)

def Goal.check (h : Memory) (v : V) : Goal → Bool
  | .same d => Properties.same v (.primitive d)
  | .slots n checks =>
    match v with
    | .object i => checkedField h i lengthKey (num n) &&
        checks.all (fun x => checkedField h i (indexKey x.1) (.primitive x.2))
    | _ => false
  | .count n => checkedField h global countKey (num n)
  | .resultCount d n => Properties.same v (.primitive d) && checkedField h global countKey (num n)
  | .completion => true
  | .noSeed => false

def observed (p : Program) (t : Trail State) (after : Memory) :=
  !t.heap.extra.bad &&
    match p.goal with
    | .noSeed => p.method.folds && !t.events.isEmpty && t.events.all ArrayCallback.Holes.absent
    | g =>
      match t.result with
      | .normal v => g.check after v
      | _ => false

variable {p : Program} {h after : Memory} {t : Trail State}

theorem no_seed (run : ArrayCallback.Executes (ops p) h (request p) t)
    (goal : p.goal = .noSeed) (obs : observed p t after = true) :
    t.result = .typeError ∧ ∀ ev ∈ t.events, ev.call = none := by
  simp only [observed,goal,Bool.and_eq_true] at obs
  obtain ⟨_,⟨fold,visited⟩,gaps⟩ := obs
  cases run with
  | typeError | thrown => cases visited
  | ready prep ran =>
    have req := (BranchScripts.same_request prep).2
    apply ArrayCallback.Holes.unseeded ran gaps
    · rw [ArrayCallback.Loop.method,req]
      exact fold
    · rw [req]
      rfl

theorem slot_claims {i n xs} (ok : Goal.check h (.object i) (.slots n xs) = true) :
    Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num n),h) ∧
    ∀ x ∈ xs, Get IteratorCells.invoke h i (indexKey x.1) (.object i)
      h.nodes.length (.normal (.primitive x.2),h) := by
  rw [Goal.check,Bool.and_eq_true,Values.checked_all] at ok
  exact ⟨checked_get ok.1,fun x found => checked_get (ok.2 x found)⟩

theorem both_checks {d n v} (ok : Goal.check h v (.resultCount d n) = true) :
    Properties.same v (.primitive d) = true ∧
    Get IteratorCells.invoke h global countKey (.object global) h.nodes.length
      (.normal (num n),h) := by
  rw [Goal.check,Bool.and_eq_true] at ok
  exact ⟨ok.1,checked_get ok.2⟩
end JsProof.Test262.ArrayDelete
