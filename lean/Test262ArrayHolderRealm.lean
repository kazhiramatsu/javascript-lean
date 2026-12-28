import Test262ArrayHolderRead

/-!
The holder is distinct from the array and the array method result.
Only a successful property Get supplies the receiver to the invocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
def ownId := 31
def holder := 32

def Program.base (p : Program) :=
  let env := ArrayZero.environment (ArrayZero.arrayObject p.method) plain plain plain
  let o := ArrayZero.rootObject.put (key "hasOwnProperty")
    (.data (.object ownId) true false true)
  ((env.setNode root o).allocate plain).2

def Program.fresh (p : Program) := (p.base.allocate plain).2

def Program.initial (p : Program) :=
  p.fresh.setNode source (literal p.home.items)

def Program.setup (p : Program) :=
  setValue p.initial holder (key p.home.property) (.object source)

def resolve (p : Program) (h : Memory) : Option ObjectId := do
  let .object i ← Indexed.read h holder (key p.home.property) | none
  guard (decide (i = source))
  guard (available p.method h i)
  return i

variable {p : Program} {h : Memory} {i : ObjectId}

theorem allocated (p : Program) :
    Boxing.New p.base plain holder p.fresh ∧ holder ≠ source ∧
    (p.home.construct = true → Boxing.Executes IteratorCells.wrappers p.base .construct .undef
      ⟨.normal holder,p.fresh,[]⟩) :=
  ⟨(Boxing.allocated_new p.base root).1,by decide,fun _ => Boxing.run_iff.mp rfl⟩

theorem source_created (p : Program) :
    p.initial.node source = some (literal p.home.items) ∧
    p.initial.node holder = some plain := ⟨rfl,rfl⟩

theorem stored (ok : p.setup = some h) :
    Set IteratorCells.invoke p.initial holder (key p.home.property) (.object source)
      (.object holder) p.initial.nodes.length (.normal true,h) := assigned ok

theorem resolved (ok : resolve p h = some i) :
    i = source ∧
    Get IteratorCells.invoke h holder (key p.home.property) (.object holder)
      h.nodes.length (.normal (.object i),h) ∧
    Get IteratorCells.invoke h i (key (methodName p.method)) (.object i)
      h.nodes.length (.normal (.object methodId),h) := by
  obtain ⟨v,ref,rest⟩ := unpack ok
  cases v with
  | object i =>
    obtain ⟨_,same,rest⟩ := unpack rest
    obtain ⟨_,found,done⟩ := unpack rest
    cases done
    exact ⟨of_decide_eq_true (guarded same),Indexed.get_data ref _,
      ArrayPrepare.installed_get (guarded found)⟩
  | _ => cases rest
end JsProof.Test262.ArrayHolder
