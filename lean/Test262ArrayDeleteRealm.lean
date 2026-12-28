import Test262ArrayDeleteSetup

/-!
The global counter is a separate object binding. Array literals define
own properties. Chained assignments evaluate the inner store first.
The finally block cleans up after the reduction, including on a throw.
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
def countKey := key "callCnt"

def Input.size : Input → Nat
  | .items xs => xs.length
  | .chain n .. => n

def Program.skeleton (p : Program) : Memory :=
  let g := p.count.elim plain (fun n => variableSlot plain countKey (num n))
  installed p.method plain plain g

def fill (h : Memory) : Input → Option Memory
  | .items xs => some (h.setNode source (literal xs))
  | .chain n a b d => do
    let o ← Arrays.construct (some arrayProto) [num n]
    let rhs ← write (h.setNode source o) source b (.primitive d)
    write rhs source a (.primitive d)

def extend (h : Memory) : Option Pair → Option Memory
  | none => some h
  | some (i,v) => write h arrayProto i (.primitive v)

def cleanup (h : Memory) : Option Pair → Option Memory
  | none => some h
  | some (i,_) => erase h arrayProto i

def Program.start (p : Program) : Option Memory := do
  match p.goal with
  | .completion => extend (← fill p.skeleton p.input) p.prototypeSlot
  | _ => fill (← extend p.skeleton p.prototypeSlot) p.input

def Program.setup (p : Program) : Option Memory := do
  remove (← p.start) p.initial

variable {p : Program} {h t : Memory} {n i a b : Nat} {d : Datum}

theorem chain_order (ok : fill h (.chain n a b d) = some t) :
    ∃ o rhs, Arrays.Constructs (some arrayProto) [num n] (some o) ∧
      Written (h.setNode source o) source b (.primitive d) rhs ∧
      Written rhs source a (.primitive d) t := by
  obtain ⟨o,make,rest⟩ := unpack ok
  obtain ⟨rhs,inner,outer⟩ := unpack rest
  exact ⟨o,rhs,Arrays.construct_iff.mp make,written inner,written outer⟩

theorem extended (ok : extend h (some (i,d)) = some t) :
    Written h arrayProto i (.primitive d) t ∧
    Get IteratorCells.invoke t arrayProto (indexKey i) (.object arrayProto)
      t.nodes.length (.normal (.primitive d),t) ∧ t.node source = h.node source := by
  have put := written ok
  refine ⟨put,put.visible,?_⟩
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := put
  exact Heap.node_setNode_other h (by decide) _

theorem cleaned (ok : cleanup h (some (i,d)) = some t) :
    Deletion.Removed h arrayProto (indexKey i) (.normal true,t) ∧
      t.node source = h.node source ∧ t.node global = h.node global ∧
      ∀ o, h.node arrayProto = some o →
        ∃ z, t.node arrayProto = some z ∧ z.own (indexKey i) = none ∧
          Arrays.lengthOf z = Arrays.lengthOf o := by
  obtain ⟨lt,del⟩ := erased ok
  refine ⟨del,(del.frame (by decide : source ≠ arrayProto)).1,
    (del.frame (by decide : global ≠ arrayProto)).1,?_⟩
  intro o src
  obtain ⟨z,there,absent,_,len⟩ := ArrayCallback.VisitDelete.length_frame del lt src
  exact ⟨z,there,absent,len⟩

theorem setup_iff : p.setup = some t ↔ ∃ h, p.start = some h ∧ Removed h p.initial t := by
  change (p.start.bind fun x => remove x p.initial) = _ ↔ _
  rw [Assign.bind_some_iff]
  exact ⟨fun ⟨h,s,r⟩ => ⟨h,s,remove_iff.mp r⟩,fun ⟨h,s,r⟩ => ⟨h,s,remove_iff.mpr r⟩⟩
end JsProof.Test262.ArrayDelete
