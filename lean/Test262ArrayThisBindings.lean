import Test262ArrayThisInvoke

/-!
The caller's Script mode, the callback's directive and its supplied
this argument are independent. The source object and array prototype
remain available through the ordinary property-lookup rules.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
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

variable {p : Program} {h : Memory} {strict : Bool} {fn : Invocation} {out : Reply}

theorem no_receiver (arg : fn.thisArg = .undef)
    (ok : Bound p strict h fn out) :
    runBody p h (if p.mode strict then .undef else .object global) = some out := by
  obtain ⟨_,self,t,bound,done⟩ := ok
  have run := ArrayCallback.bindThis_iff.mpr bound
  rw [arg] at run
  cases m : p.mode strict <;> rw [m] at run <;> cases run <;> exact done

theorem directive {start fold seed answer} (form : p.form = .strict start fold seed answer)
    (arg : fn.thisArg = .undef) (ok : Bound p strict h fn out) :
    out.1 = .normal (flag answer) ∧
    Set IteratorCells.invoke h global correctKey (flag true) (.object global)
      h.nodes.length (.normal true,out.2) := by
  have ran := no_receiver arg ok
  have yes : p.mode strict = true := by rw [Program.mode,form]; cases strict <;> rfl
  rw [yes,ite_eq_left rfl,runBody,form] at ran
  obtain ⟨t,put,done⟩ := unpack ran
  cases done
  exact ⟨rfl,IteratorMutate.assigned put⟩

theorem uses_global {scope name outer inner want} (form : p.form = .shadow scope name outer inner want)
    (arg : fn.thisArg = .undef) (ok : Bound p false h fn out) :
    ∃ v, Get IteratorCells.invoke h global (key name) (.object global) h.nodes.length (.normal v,h) ∧
      (if p.method = .forEach then
        out.1 = .normal .undef ∧ Set IteratorCells.invoke h control resultKey v (.object control)
          h.nodes.length (.normal true,out.2)
      else out = (.normal v,h)) := by
  have ran := no_receiver arg ok
  have sloppy : p.mode false = false := by rw [Program.mode,form];rfl
  rw [sloppy,ite_eq_right Bool.false_ne_true,runBody,form] at ran
  obtain ⟨v,hit,rest⟩ := unpack ran
  refine ⟨v,Indexed.get_data hit _,?_⟩
  by_cases isEach : p.method = .forEach
  · rw [ite_eq_left isEach] at rest ⊢
    obtain ⟨_,put,done⟩ := unpack rest
    cases done
    exact ⟨rfl,IteratorMutate.assigned put⟩
  · rw [ite_eq_right isEach] at rest ⊢
    cases rest
    rfl

def startCall (p : Program) (strict : Bool) (h : Memory) : Option (Trail State) := do
  guard (decide (Indexed.read h source (key (methodName p.method)) = some (Value.object methodId)))
  ArrayCallback.run (ops p strict) h p.request 1

def Called (p : Program) (strict : Bool) (h : Memory) (log : Trail State) :=
  Indexed.read h source (key (methodName p.method)) = some (Value.object methodId) ∧
  ArrayCallback.Executes (ops p strict) h p.request log ∧ log.events.length ≤ 1

theorem called_iff {log} : startCall p strict h = some log ↔ Called p strict h log := by
  constructor
  · intro ok
    obtain ⟨_,found,ran⟩ := unpack ok
    exact ⟨of_decide_eq_true (guarded found),ArrayCallback.run_iff.mp ran⟩
  · rintro ⟨found,ran⟩
    rw [startCall,found]
    exact ArrayCallback.run_iff.mpr ran

theorem Called.dispatch {log} (ok : Called p strict h log) :
    Get IteratorCells.invoke h source (key (methodName p.method)) (.object source)
      h.nodes.length (.normal (.object methodId),h) :=
  Indexed.get_data ok.1 _
end JsProof.Test262.ArrayThis
