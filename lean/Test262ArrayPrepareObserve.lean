import Test262ArrayPrepareEarly
import Test262ArrayThisObserve

/-!
Calls through Array.prototype.method.call are distinct from an
inherited call on an array. Match all observations on the final heap,
including the absence of callback activity after an early failure.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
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
open ArrayThis (checkedField checked_get)

def Call.lookup (p : Call) : Bool :=
  checkedField p.initial arrayCtor (key "prototype") (.object arrayProto) &&
  available p.method p.initial arrayProto &&
  checkedField p.initial methodId (key "call") (.object callId)

theorem looked_up {p : Call} (ok : p.lookup = true) :
    let h := p.initial
    Get IteratorCells.invoke h arrayCtor (key "prototype") (.object arrayCtor)
      h.nodes.length (.normal (.object arrayProto),h) ∧
    Get IteratorCells.invoke h arrayProto (key (methodName p.method)) (.object arrayProto)
      h.nodes.length (.normal (.object methodId),h) ∧
    Get IteratorCells.invoke h methodId (key "call") (.object methodId)
      h.nodes.length (.normal (.object callId),h) := by
  obtain ⟨left,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨checked_get a,installed_get b,checked_get c⟩

def Finish.check (goal : Finish) (tr : Trail State) : Bool :=
  match goal,tr.result with
  | .range,.throwValue e => tr.events.isEmpty && freshError tr.heap e rangeProto
  | .invalid v,.typeError => tr.events.isEmpty &&
    checkedField tr.heap global (key "accessed") (flag v)
  | .direct want,.normal v => decide (v = flag want)
  | .saved want,.normal _ => checkedField tr.heap global (key "testResult") (flag want)
  | .length n item,.normal (.object i) =>
    checkedField tr.heap i lengthKey (num n) &&
      match item with
      | some x => checkedField tr.heap i (indexKey 0) (num x)
      | none => true
  | _,_ => false

def Call.check (p : Call) (tr : Trail State) : Bool :=
  !tr.heap.extra.bad && p.goal.check tr &&
  (!p.checksFlags || checkedField tr.heap global p.firstKey (flag true) &&
    checkedField tr.heap global p.secondKey (flag true))

def Executed (p : Call) (t : Memory) :=
  p.lookup = true ∧ ∃ tr, ArrayCallback.Executes (ops p) p.initial p.request tr ∧
    tr.events.length ≤ 8 ∧ p.check tr = true ∧ t = tr.heap

def Call.run (p : Call) : Option Memory := do
  guard p.lookup
  let tr ← ArrayCallback.run (ops p) p.initial p.request 8
  guard (p.check tr)
  return tr.heap

variable {p : Call} {t : Memory} {tr : Trail State}

theorem execute_iff : p.run = some t ↔ Executed p t := by
  constructor
  · intro ok
    obtain ⟨_,look,run⟩ := unpack ok
    obtain ⟨tr,ran,rest⟩ := unpack run
    obtain ⟨_,seen,eq⟩ := unpack rest
    obtain ⟨done,room⟩ := ArrayCallback.run_iff.mp ran
    exact ⟨guarded look,tr,done,room,guarded seen,(Option.some.inj eq).symm⟩
  · rintro ⟨found,tr,ran,room,seen,rfl⟩
    rw [Call.run,found,ArrayCallback.run_iff.mpr ⟨ran,room⟩]
    dsimp only [Bind.bind,Option.bind]
    rw [seen]
    rfl

theorem both_observed (ok : Executed p t) (checks : p.checksFlags = true) :
    Get IteratorCells.invoke t global p.firstKey (.object global) t.nodes.length
      (.normal (flag true),t) ∧
    Get IteratorCells.invoke t global p.secondKey (.object global) t.nodes.length
      (.normal (flag true),t) := by
  obtain ⟨_,_,_,_,seen,rfl⟩ := ok
  simp only [Call.check,checks,Bool.not_true,Bool.false_or,Bool.and_eq_true] at seen
  exact ⟨checked_get seen.2.1,checked_get seen.2.2⟩

theorem caught_before_callback {v} (ok : Executed p t) (goal : p.goal = .invalid v) :
    ArrayCallback.Executes (ops p) p.initial p.request ⟨.typeError,t,[]⟩ ∧
      Get IteratorCells.invoke t global (key "accessed") (.object global) t.nodes.length
        (.normal (flag v),t) := by
  obtain ⟨_,⟨r,w,es⟩,ran,_,seen,rfl⟩ := ok
  have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp seen).1).2
  rw [goal] at accepted
  cases r <;> cases es <;> first | contradiction | skip
  change checkedField t global (key "accessed") (flag v) = true at accepted
  exact ⟨ran,checked_get accepted⟩
end JsProof.Test262.ArrayPrepare
