import Test262ArrayFormalsCall

/-!
Every attempted index is below the function's arity. This bound is
independent of the order and size of the indexed assignments. Every
actual callback receives four arguments in their specified order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFormals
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
open Defaults (Formal arity)
open FunctionMetadata (FunctionValue)
open ArrayCallback (Event Visits Executes)
variable {p : Program} {h : Memory} {tr : Trail State} {ev : Event} {fn : Invocation}

theorem visits (ok : p.setup = some h) (use : usable p h = true)
    (exec : Executes (ops p) h (request p) tr) :
    Visits (loop p) h (loop p).begin 0 tr := by
  have done := prepared ok use
  cases exec with
  | typeError early | thrown early => rw [done] at early; cases early
  | ready prep ran =>
    rw [done] at prep
    cases prep
    exact ran

theorem below (path : Visits (loop p) h (loop p).begin 0 tr)
    (seen : ev ∈ tr.events) : ev.index < arity p.formals := by
  obtain ⟨_,_,_,_,_,inside,ran,rfl⟩ := path.locate seen
  rw [ArrayCallback.tick_index ran]
  exact (loop p).window.within inside

theorem no_extra_index (path : Visits (loop p) h (loop p).begin 0 tr)
    {i : Nat} (outside : arity p.formals ≤ i) :
    ∀ e ∈ tr.events, e.index ≠ i := by
  intro e mem
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (below path mem) outside)

def Called (p : Program) (e : Event) (fn : Invocation) : Prop :=
  ∃ prev cur before out,
    fn = ⟨.object mapFn,.undef,[prev,cur,num e.index,.object source]⟩ ∧
      invoke p.probe before fn = some out

theorem callback_args (use : usable p h = true) (path : Visits (loop p) h (loop p).begin 0 tr)
    (seen : ev ∈ tr.events) (called : ev.call = some fn) : Called p ev fn := by
  obtain ⟨_,s,_,_,_,_,tick,rfl⟩ := path.locate seen
  obtain ⟨x,u,out,_,planned,ran,_⟩ := ArrayCallback.actual_invocation tick called
  have fold : (loop p).method.folds = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp use).1).1
  rw [ArrayCallback.Loop.callFor,fold] at planned
  cases prev : s.accumulator with
  | none => rw [prev] at planned; cases planned
  | some v =>
    rw [prev] at planned
    cases planned
    exact ⟨v,x,u,out,rfl,ran⟩

theorem default_bound (path : Visits (loop p) h (loop p).begin 0 tr)
    (before after : List Formal) (name init)
    (splitAt : p.formals = before ++ ⟨name,some init⟩ :: after)
    (simple : ∀ x ∈ before, x.init = none)
    (seen : ev ∈ tr.events) : ev.index < before.length := by
  have under := below path seen
  rwa [splitAt,Defaults.arity_until _ _ _ _ simple] at under
end JsProof.Test262.ArrayFormals
