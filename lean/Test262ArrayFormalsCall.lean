import Test262ArrayFormalsRealm

/-!
The callback writes only on the matching index and falls through
to undefined. The accumulator and current value are separate inputs.
Neither reduce direction allocates an array through species.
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
def Probe.matches (b : Probe) (previous current : V) :=
  GeneratorMeta.strict (if b.previous then previous else current) (.primitive b.value)

def invoke (b : Probe) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let [prev,cur,index,.object id] := fn.args | none
  guard (decide (id = source))
  if GeneratorMeta.strict index (num b.index) then
    return (.normal .undef,← setValue h global resultKey (flag (b.matches prev cur)))
  return (.normal .undef,h)

def ops (p : Program) : ArrayCallback.Ops State :=
  { IteratorCells.callback .undef with invoke := invoke p.probe }

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.initialValue.map Value.primitive⟩

def loop (p : Program) : ArrayCallback.Loop State :=
  ⟨ops p,request p,source,arity p.formals,none⟩

def usable (p : Program) (h : Memory) :=
  p.method.folds && decide (arity p.formals ≤ ArraySearch.limit) &&
    ArrayInherited.lookup p.method false source h

variable {p : Program} {h : Memory} {b : Probe} {v cur idx : V} {r : Reply}

theorem callback_sets (selected : GeneratorMeta.strict idx (num b.index) = true)
    (ok : invoke b h ⟨.object mapFn,.undef,[v,cur,idx,.object source]⟩ = some r) :
    r.1 = .normal .undef ∧ Set IteratorCells.invoke h global resultKey (flag (b.matches v cur))
      (.object global) h.nodes.length (.normal true,r.2) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  rw [selected] at rest
  obtain ⟨_,set,done⟩ := unpack rest
  cases done
  exact ⟨rfl,assigned set⟩

theorem callback_skips (other : GeneratorMeta.strict idx (num b.index) = false) :
    invoke b h ⟨.object mapFn,.undef,[v,cur,idx,.object source]⟩ = some (.normal .undef,h) := by
  dsimp only [invoke]
  rw [other]
  rfl

theorem fold_plain {m : Method} (folds : m.folds = true) (n : Nat) :
    m.allocation n = none := by cases m <;> first | rfl | cases folds

theorem lookup (ok : usable p h = true) :
    Get IteratorCells.invoke h arrayCtor (key "prototype") (.object arrayCtor)
      h.nodes.length (.normal (.object arrayProto),h) ∧
    Get IteratorCells.invoke h arrayProto (key (methodName p.method)) (.object arrayProto)
      h.nodes.length (.normal (.object methodId),h) ∧
    Get IteratorCells.invoke h methodId (key "call") (.object methodId)
      h.nodes.length (.normal (.object callId),h) := by
  obtain ⟨_,lookup⟩ := Bool.and_eq_true_iff.mp ok
  dsimp only [ArrayInherited.lookup,Bool.false_eq_true,ite_false] at lookup
  obtain ⟨left,c⟩ := Bool.and_eq_true_iff.mp lookup
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp left
  exact ⟨checked_get a,ArrayPrepare.installed_get b,checked_get c⟩

theorem prepared (ok : p.setup = some h) (use : usable p h = true) :
    ArrayCallback.prepare (ops p) h (request p) = some (.normal (loop p),h) := by
  obtain ⟨left,_⟩ := Bool.and_eq_true_iff.mp use
  obtain ⟨fold,cap⟩ := Bool.and_eq_true_iff.mp left
  have read : (ops p).base.get h source lengthKey =
      some (.normal (num (arity p.formals)),h) := get_iff.mp (length_read ok)
  have measure : (ops p).base.convert h (num (arity p.formals)) =
      some (.normal (ArraySearch.truncate (.ofNat (arity p.formals))),h) := rfl
  have box : ArraySearch.toObject (ops p).base h (request p).receiver =
      some (.normal source,h) := rfl
  rw [ArrayCallback.captured box read measure,ArraySearch.length_nat (of_decide_eq_true cap)]
  exact ArrayCallback.no_allocation rfl (fold_plain fold _)
end JsProof.Test262.ArrayFormals
