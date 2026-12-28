import Test262ArrayOrderCall

/-!
A callback's decoded index is exactly the index visited by the
algorithm. Empty slots may lack calls. Ordering of every pair of
recorded visits follows from the shared trace and the method window.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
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
open Compound.ArithmeticNumber (sum)
open ArrayCallback (Event Loop traceAt Progress)

variable {p : Program} {h : Memory} {q : Loop State} {tr : Trail State}
  {ev a b : Event} {fn : Invocation} {i j : Nat}

theorem plan_index {s : Progress} {v}
    (receiver : q.receiver = source) (method : q.method = p.method)
    (small : i ≤ ArraySearch.limit) (call : q.callFor s i v = some fn) :
    position p.method.folds fn.args = some i := by
  rw [ArrayCallback.Loop.callFor,receiver,method] at call
  cases folds : p.method.folds
  · rw [folds] at call
    cases call
    exact (position_exact v .undef small).1
  · rw [folds] at call
    cases old : s.accumulator with
    | none => rw [old] at call; cases call
    | some prev =>
      rw [old] at call
      cases call
      exact (position_exact v prev small).2

theorem callback_at (ok : ArrayCallback.Executes (ops p) h (request p) tr)
    (mem : ev ∈ tr.events) (called : ev.call = some fn) :
    position p.method.folds fn.args = some ev.index ∧
      ∃ prior result, runBody p.observer p.method.descending prior ev.index = some result := by
  cases ok with
  | typeError | thrown => cases mem
  | @ready t loop tr prep visits =>
    obtain ⟨receiver,cap⟩ := ArrayCallback.prepared_object (i:=source) (r:=request p) rfl prep
    obtain ⟨prior,s,pos,tick,_,inside,ran,rfl⟩ := visits.locate mem
    obtain ⟨x,u,result,_,plan,executed,_⟩ := ArrayCallback.actual_invocation ran called
    have small : tick.event.index ≤ ArraySearch.limit := by
      rw [ArrayCallback.tick_index ran]
      exact Nat.le_trans (Nat.le_of_lt (loop.window.within inside)) cap
    obtain ⟨installed,requestEq⟩ := BranchScripts.same_request prep
    have method : loop.method = p.method := congrArg ArrayCallback.Request.method requestEq
    have same := plan_index receiver method small plan
    rw [installed] at executed
    change invoke p u fn = some result at executed
    obtain ⟨_,_,rest⟩ := unpack executed
    rw [same] at rest
    exact ⟨same,u,result,rest⟩

theorem ordered (ok : ArrayCallback.Executes (ops p) h (request p) tr)
    (left : traceAt tr.events i = some a) (right : traceAt tr.events j = some b)
    (prior : i < j) :
    a.index ≠ b.index ∧
      (if p.method.descending then b.index < a.index else a.index < b.index) := by
  cases ok with
  | typeError | thrown => cases left
  | @ready t loop tr prep visits =>
    have method : loop.method = p.method :=
      congrArg ArrayCallback.Request.method (BranchScripts.same_request prep).2
    rw [← method]
    exact ⟨visits.no_repeat left right prior,visits.strict_order left right prior⟩

def Ordered (p : Program) (tr : Trail State) : Prop :=
  (∀ i j a b, traceAt tr.events i = some a → traceAt tr.events j = some b → i < j →
    a.index ≠ b.index ∧
      (if p.method.descending then b.index < a.index else a.index < b.index)) ∧
  (∀ e ∈ tr.events, ∀ f, e.call = some f →
    position p.method.folds f.args = some e.index ∧
    ∃ prior result, runBody p.observer p.method.descending prior e.index = some result)

theorem ordered_result (ok : ArrayCallback.Executes (ops p) h (request p) tr) : Ordered p tr :=
  ⟨fun _ _ _ _ => ordered ok,fun _ mem _ => callback_at ok mem⟩
end JsProof.Test262.ArrayOrder
