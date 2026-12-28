import Test262ArrayOrderRead

/-!
The order probe has its own array identity. The callback counter,
result and reverse cursor are mutable bindings on the Script global.
Postfix update preserves the old number while writing the new one.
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
def calledKey := key "called"
def watchKey := key "kIndex"
def seenKey := key "accessed"
def resultKey := key "result"
def lastKey := key "lastIdx"

def Init.bindings (a : Init) :=
  let marks := variableSlot plain watchKey (.object control)
  let g := a.result.elim marks (fun b => variableSlot marks resultKey (flag b))
  a.count.elim g (fun n => variableSlot g calledKey (num n))

def Program.bindings (p : Program) :=
  match p.observer with
  | .keys a _ => a.bindings
  | .countdown seen result .. =>
    let g := variableSlot plain seenKey (flag seen)
    variableSlot (variableSlot g resultKey (flag result)) lastKey .undef

def Program.initial (p : Program) :=
  installed p.method (literal p.input) (literal []) p.bindings

def previous (n : Number) := sum n (.ofInt (-1))

def last (h : Memory) : Option Number := do
  let .primitive (.number len) ← Indexed.read h source lengthKey | none
  previous len

def Program.setup (p : Program) : Option Memory := do
  let h := p.initial
  match p.observer with
  | .keys .. => return h
  | .countdown .. => setValue h global lastKey (.primitive (.number (← last h)))

def decrement (h : Memory) : Option (Number × Memory) := do
  let .primitive (.number n) ← Indexed.read h global lastKey | none
  let next ← previous n
  return (n,← setValue h global lastKey (.primitive (.number next)))

def bump (h : Memory) (a : Init) : Option Memory := do
  if a.count.isSome then return (← IteratorMutate.increment h global calledKey).2
  return h

variable {p : Program} {h t : Memory} {n : Number}

theorem two_arrays (p : Program) :
    p.initial.node source = some (literal p.input) ∧
    p.initial.node control = some (literal []) ∧ source ≠ control := by
  have eq := ArrayPrepare.installed_shape p.method (literal p.input) (literal []) p.bindings
  exact ⟨eq.1,eq.2.2.1,by decide⟩

theorem last_read (ok : last h = some n) :
    ∃ len, Get IteratorCells.invoke h source lengthKey (.object source)
      h.nodes.length (.normal (.primitive (.number len)),h) ∧ previous len = some n := by
  obtain ⟨v,found,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number v => exact ⟨v,Indexed.get_data found _,rest⟩
    | _ => cases rest
  | _ => cases rest

theorem decremented (ok : decrement h = some (n,t)) :
    ∃ next, Get IteratorCells.invoke h global lastKey (.object global)
      h.nodes.length (.normal (.primitive (.number n)),h) ∧ previous n = some next ∧
      Set IteratorCells.invoke h global lastKey (.primitive (.number next)) (.object global)
        h.nodes.length (.normal true,t) := by
  obtain ⟨v,found,rest⟩ := unpack ok
  cases v with
  | primitive d =>
    cases d with
    | number old =>
      obtain ⟨next,sub,rest⟩ := unpack rest
      obtain ⟨_,put,done⟩ := unpack rest
      cases done
      exact ⟨next,Indexed.get_data found _,sub,assigned put⟩
    | _ => cases rest
  | _ => cases rest

theorem bumped {a : Init} (on : a.count.isSome = true) (ok : bump h a = some t) :
    ∃ x y, Get IteratorCells.invoke h global calledKey (.object global)
      h.nodes.length (.normal (.primitive (.number x)),h) ∧ sum x (.ofNat 1) = some y ∧
      Set IteratorCells.invoke h global calledKey (.primitive (.number y)) (.object global)
        h.nodes.length (.normal true,t) := by
  rw [bump,on] at ok
  obtain ⟨⟨_,_⟩,written,done⟩ := unpack ok
  cases done
  obtain ⟨_,_,hit,added,_,put⟩ := IteratorMutate.increased written
  exact ⟨_,_,Indexed.get_data hit _,added,put⟩
end JsProof.Test262.ArrayOrder
