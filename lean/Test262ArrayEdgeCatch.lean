import Test262ArrayEdgeFold

/-!
Check the thrown object by identity, then its length and both fields
of each requested pair. A TypeError or fallback Test262Error cannot
satisfy the catch condition. No unvisited suffix yields a success.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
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
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

def Pair.check (h : Memory) (a : Pair) :=
  match Indexed.read h control (indexKey a.position) with
  | some (.object i) =>
    checkedField h i lengthKey (num 2) &&
    checkedField h i (indexKey 0) (.primitive a.item) &&
    checkedField h i (indexKey 1) (num a.index)
  | _ => false

def readOk (e : Event) :=
  match e.slot with
  | .normal _ => true
  | _ => false

def Fold.observed (f : Fold) (tr : Trail State) :=
  !tr.heap.extra.bad && tr.events.all readOk &&
    decide (tr.result = .throwValue (.object control)) &&
    (checkedField tr.heap control lengthKey (num f.length) && f.pairs.all (Pair.check tr.heap))

def Fold.run (f : Fold) : Option (Trail State) := do
  let h ← f.setup
  guard (f.begin h)
  let tr ← ArrayCallback.run (ops f) h request 16
  guard (f.observed tr)
  return tr

def Fold.FinalCall (f : Fold) (tr : Trail State) :=
  ∃ earlier last fn prior x idx, tr.events = earlier ++ [last] ∧ last.call = some fn ∧
    fn.args = [.object control,.primitive x,.primitive idx,.object source] ∧
    record prior x idx = some tr.heap ∧ GeneratorMeta.strict (.primitive x) (.primitive f.stopping) = true

def Fold.Complete (f : Fold) (tr : Trail State) :=
  ∃ h, f.setup = some h ∧ f.begin h = true ∧
    Executes (ops f) h request tr ∧ tr.events.length ≤ 16 ∧
    f.observed tr = true ∧ f.FinalCall tr

variable {f : Fold} {h : Memory} {tr : Trail State} {pair : Pair}

theorem compare_values (ok : pair.check h = true) :
    ∃ i, Get IteratorCells.invoke h control (indexKey pair.position) (.object control)
      h.nodes.length (.normal (.object i),h) ∧
      Get IteratorCells.invoke h i lengthKey (.object i) h.nodes.length (.normal (num 2),h) ∧
      Get IteratorCells.invoke h i (indexKey 0) (.object i) h.nodes.length
        (.normal (.primitive pair.item),h) ∧
      Get IteratorCells.invoke h i (indexKey 1) (.object i) h.nodes.length
        (.normal (num pair.index),h) := by
  rw [Pair.check] at ok
  cases a : Indexed.read h control (indexKey pair.position) with
  | none => rw [a] at ok;cases ok
  | some v =>
    rw [a] at ok
    cases v with
    | object i =>
      obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,first⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨i,Indexed.get_data a _,checked_get len,checked_get first,checked_get last⟩
    | _ => cases ok

theorem observed_reads (ok : f.observed tr = true) :
    ∀ e ∈ tr.events, ArrayCallback.NormalRead e := by
  obtain ⟨left,_⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  have all := (Values.checked_all _ _).mp (Bool.and_eq_true_iff.mp left).2
  intro e mem
  have hit := all e mem
  rw [readOk] at hit
  cases slot : e.slot with
  | normal v => exact ⟨v,slot⟩
  | _ => rw [slot] at hit;cases hit

theorem last_call (start : f.begin h = true)
    (exec : Executes (ops f) h request tr) (observed : f.observed tr = true) : f.FinalCall tr := by
  have caught := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp observed).1).2
  have done := prepared start
  cases exec with
  | typeError early | thrown early => rw [done] at early;cases early
  | ready prep visits =>
    rw [done] at prep
    cases prep
    obtain ⟨_,_,_,_,trace,called,ran⟩ := visits.thrown_last rfl (observed_reads observed) caught
    obtain ⟨_,_,args,stored,hit⟩ := thrown_after_push (stop:=f.stopping) ran
    exact ⟨_,_,_,_,_,_,trace,called,args,stored,hit⟩

theorem fold_iff : f.run = some tr ↔ f.Complete tr := by
  constructor
  · intro ok
    obtain ⟨_,init,rest⟩ := unpack ok
    obtain ⟨_,yes,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,seen,done⟩ := unpack rest
    cases done
    obtain ⟨exec,bound⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨_,init,guarded yes,exec,bound,guarded seen,last_call (guarded yes) exec (guarded seen)⟩
  · rintro ⟨_,init,yes,run,bound,seen,_⟩
    rw [Fold.run,init]
    dsimp only [Bind.bind,Option.bind]
    rw [yes,ArrayCallback.run_iff.mpr ⟨run,bound⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [seen];rfl
end JsProof.Test262.ArrayEdge
