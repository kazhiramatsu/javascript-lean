import Test262ArrayHookSetup

/-!
Freeze walks the receiver's own keys after preventing extensions.
Defining a length descriptor without a value takes the ordinary branch of
ArraySetLength. In either case execute the counter increment afterwards.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

def protect (h : Memory) : Protection → Option Memory
  | .freeze => do
    let (.normal true,t) ← Integrity.run Integrity.ordinary h source (.set .frozen) | none
    return t
  | .lock => do
    let t ← Shape.length.read h
    let o ← t.node source
    let next ← Properties.define o lengthKey Shape.length.fields
    return t.setNode source next

def Protected (h : Memory) (x : Protection) (t : Memory) :=
  match x with
  | .freeze => Integrity.Runs Integrity.ordinary h source (.set .frozen) (.normal true,t)
  | .lock => ∃ u o after, Shape.length.Read h u ∧ u.node source = some o ∧
      Properties.Applied o lengthKey Shape.length.fields after ∧
      Arrays.ordinary o Shape.length.fields = (true,after) ∧ t = u.setNode source after

variable {h t : Memory} {change : Protection}

theorem protected_by (ok : protect h change = some t) : Protected h change t := by
  cases change with
  | freeze =>
    obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack ok
    cases status with
    | normal b =>
      cases b <;> cases rest
      exact Integrity.run_iff.mp ran
    | _ => cases rest
  | lock =>
    obtain ⟨u,desc,rest⟩ := unpack ok
    obtain ⟨o,found,rest⟩ := unpack rest
    obtain ⟨z,made,done⟩ := unpack rest
    cases done
    exact ⟨u,o,z,read desc,found,Properties.define_iff.mp made,by rw [Arrays.ordinary,made],rfl⟩

theorem frozen {one : Bool} (hit : h.node source = some (sparse one))
    (ok : protect h .freeze = some t) :
    t.node source = some (Integrity.protect .frozen (sparse one)) ∧
    (Integrity.protect .frozen (sparse one)).own lengthKey =
      some (Arrays.lengthDesc (startLength one) false) := by
  have uniq : (sparse one).Unique := by
    change [lengthKey].Nodup
    decide
  have run := Integrity.run_iff.mpr (protected_by ok)
  rw [Integrity.run_set hit uniq] at run
  cases run
  exact ⟨Heap.node_setNode hit _,rfl⟩

def Program.body (p : Program) (h : Memory) : Option Memory := do
  guard (checkedField h global (key "array") (.object source))
  let t ← protect h p.change
  let (_,u) ← increment t global (key p.counter)
  return u

def Body (p : Program) (h u : Memory) :=
  Get IteratorCells.invoke h global (key "array") (.object global) h.nodes.length
    (.normal (.object source),h) ∧
  ∃ t old new, Protected h p.change t ∧
    Get IteratorCells.invoke t global (key p.counter) (.object global) t.nodes.length
       (.normal (.primitive (.number old)),t) ∧
    Compound.ArithmeticNumber.sum old (.ofNat 1) = some new ∧
    Set IteratorCells.invoke t global (key p.counter) (.primitive (.number new)) (.object global)
      t.nodes.length (.normal true,u)

theorem body {p : Program} (ok : p.body h = some t) : Body p h t := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨g,done,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,counted,eq⟩ := unpack rest
  cases eq
  obtain ⟨old,new,found,added,_,written⟩ := increased counted
  exact ⟨checked_get (guarded valid),g,old,new,protected_by done,
    Indexed.get_data found _,added,written⟩
end JsProof.Test262.ArrayHook
