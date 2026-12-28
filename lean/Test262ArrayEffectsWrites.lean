import Test262ArrayEffectsValue
import ObjectArrayVisitWrite

/-!
Dynamic index computation resolves the original receiver and
captures the property key before computing the assigned value.
Only ordinary inputs allow indexed updates in this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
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
def outer (f : Frame) (h : Memory) (x : String) :=
  (localValue f x).isNone && (globalValue h x).isSome

def Action.run (ordinary : Bool) (f : Frame) (h : Memory) : Action → Option Memory
  | .save x e => do
    guard (outer f h x)
    setValue h global (key x) (← e.eval f h)
  | .count x => do
    guard (outer f h x)
    return (← IteratorMutate.increment h global (key x)).2
  | .write sub n e => do
    guard ordinary
    let k ← destination f h sub n
    let v ← e.eval f h
    setValue h source k v

inductive Acted (ordinary : Bool) (f : Frame) (h : Memory) : Action → Memory → Prop
  | save {e : Expr} : outer f h x = true → e.eval f h = some v →
      Set IteratorCells.invoke h global (key x) v (.object global)
        h.nodes.length (.normal true,t) → Acted ordinary f h (.save x e) t
  | count : outer f h x = true →
      Get IteratorCells.invoke h global (key x) (.object global) h.nodes.length
        (.normal (.primitive (.number old)),h) →
      Compound.ArithmeticNumber.sum old (.ofNat 1) = some new →
      Set IteratorCells.invoke h global (key x) (.primitive (.number new)) (.object global)
        h.nodes.length (.normal true,t) → Acted ordinary f h (.count x) t
  | write {e : Expr} : ordinary = true → destination f h sub n = some k → e.eval f h = some v →
      Set IteratorCells.invoke h source k v (.object source)
        h.nodes.length (.normal true,t) → Acted ordinary f h (.write sub n e) t

variable {f : Frame} {h t : Memory} {ordinary : Bool} {a : Action}

theorem acted (ran : a.run ordinary f h = some t) : Acted ordinary f h a t := by
  cases a with
  | save =>
    obtain ⟨_,out,rest⟩ := unpack ran
    obtain ⟨_,hit,stored⟩ := unpack rest
    exact .save (guarded out) hit (assigned stored)
  | count =>
    obtain ⟨_,out,rest⟩ := unpack ran
    obtain ⟨⟨_,_⟩,inc,done⟩ := unpack rest
    cases done
    obtain ⟨_,_,hit,sum,_,write⟩ := IteratorMutate.increased inc
    exact .count (guarded out) (Indexed.get_data hit _) sum write
  | write =>
    obtain ⟨_,normal,rest⟩ := unpack ran
    obtain ⟨_,k,rest⟩ := unpack rest
    obtain ⟨_,hit,stored⟩ := unpack rest
    exact .write (guarded normal) k hit (assigned stored)

theorem next_probe {sub n e k o old w c}
    (ran : Acted ordinary f h (.write sub n e) t)
    (whereTo : destination f h sub n = some (indexKey k)) (node : h.node source = some o)
    (own : o.own (indexKey k) = some (.data old true w c)) (m : Method) :
    ∃ v, e.eval f h = some v ∧ ArraySearch.probe (IteratorCells.callback .undef).base
      m.probe t source k = some (.normal (some v),t) := by
  cases ran with
  | write _ dest result set =>
    rw [whereTo] at dest
    cases dest
    exact ⟨_,result,ArrayCallback.VisitWrite.subsequent node own set _⟩
end JsProof.Test262.ArrayEffects
