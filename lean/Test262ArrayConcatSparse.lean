import Test262ArrayConcatSparseCompare

/-!
Carry the same object through both calls. Assigning its length is
an ordinary Set, separate from final array-exotic length assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatSparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcat.Sparse (free)


def Program.initial (p : Program) :=
  let obj := plain.put lengthKey (.fresh (num p.initialSize))
  ArrayConcatItems.initial plain obj (variableSlot plain (key "obj") (.object control))

def update (h : Memory) (k : Key) (v : V) : Option Memory := do
  guard (checkedField h global (key "obj") (.object control))
  setValue h control k v

def Updated (h : Memory) (k : Key) (v : V) (t : Memory) :=
  Reads h global (key "obj") (.object control) ∧
    Set IteratorCells.invoke h control k v (.object control) h.nodes.length (.normal true,t)

theorem updated {h t k v} (ok : update h k v = some t) : Updated h k v t := by
  obtain ⟨_,name,set⟩ := unpack ok
  exact ⟨checked_get (guarded name),assigned set⟩

def Program.run (p : Program) : Option Memory := do
  let t ← update p.initial spreadKey (flag true)
  let u ← p.first t
  let v ← update u lengthKey (num p.updated)
  p.last v

def Program.Completed (p : Program) (z : Memory) :=
  Reads p.initial symbolCtor (key "isConcatSpreadable") (.symbol spread) ∧
    ∃ t u v, Updated p.initial spreadKey (flag true) t ∧ p.First t u ∧
      Updated u lengthKey (num p.updated) v ∧ p.Last v z

theorem completed {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨t,flag,ok⟩ := unpack ok
  obtain ⟨u,test,ok⟩ := unpack ok
  obtain ⟨v,size,ok⟩ := unpack ok
  exact ⟨checked_get rfl,t,u,v,updated flag, first test,updated size,last ok⟩

def verify (p : Program) := p.run.isSome

def Passed (p : Program) := ∃ z, p.Completed z

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases done : p.run with
  | none => rw [done] at ok;cases ok
  | some z => exact ⟨z,completed done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayConcatSparse
