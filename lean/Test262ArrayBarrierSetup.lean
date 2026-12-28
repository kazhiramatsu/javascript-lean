import Test262ArrayBarrierRead

/-!
Allocate and decode the two descriptor objects with ordinary
ToPropertyDescriptor, then validate their numeric definitions by
the array-exotic path. The state records a proof of a blocked resize.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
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
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

structure Snapshot where
  n : Nat
  before : Heap Unit
  after : Heap Unit
  evidence : Arrays.Barrier.Evidence before source n after

inductive Phase where
  | initial
  | unsupported
  | resized (step : Snapshot)
  | consumed (step : Snapshot)

abbrev Memory := Heap Phase
abbrev Reply := Outcome Phase V

def forget (h : Memory) : Heap Unit := ⟨h.nodes,()⟩

theorem recorded {h t : Memory} {n} (step : Arrays.Barrier.Evidence h source n t) :
    Arrays.Barrier.Evidence (forget h) source n (forget t) := by
  obtain ⟨o,old,z,node,len,lt,valid,block,rfl⟩ := step.partialWrite
  exact ⟨o,old,z,node,len,lt,valid,block,rfl⟩

def resultKey := key "testResult"
def Program.begin (p : Program) : Memory :=
  let g := match p.cb.response with
    | .mark b _ => variableSlot plain resultKey (flag b)
    | _ => plain
  ⟨(ArrayPrepare.installed p.method (literal p.input) plain g).nodes,.initial⟩

def hooks : Properties.Hooks Phase :=
  ⟨fun _ _ _ h => (.typeError,h),fun _ i => decide (i = control ∨ i = expected)⟩

def attributes (getter : ObjectId) (config : Bool) :=
  let d := plain.put Properties.Field.getter.key (.fresh (.object getter))
  d.put Properties.Field.configurable.key (.fresh (flag config))

def fields (getter : ObjectId) (config : Bool) : Fields :=
  {getter:=some (some getter),configurable:=some config}

def install (h : Memory) (i getter : Nat) (config : Bool) : Option Memory := do
  let (x,u) := h.allocate (attributes getter config)
  let (.normal d,t) ← Properties.toDescriptor hooks u u.nodes.length (.object x) | none
  guard (decide (d = fields getter config))
  let o ← t.node source
  let (n,w) ← Arrays.lengthOf o
  let z ← Arrays.element o n w (indexKey i) d
  return t.setNode source z

def Program.setup (p : Program) : Option Memory := do
  let t ← install p.begin p.defs.fixed control false
  install t p.defs.trigger expected true

def Installed (h : Memory) (i getter : Nat) (config : Bool) (t : Memory) : Prop :=
  let (x,u) := h.allocate (attributes getter config)
  ∃ v o n w z,
    Properties.Converts hooks x u.nodes.length u {} Properties.order
      (.normal (fields getter config),v) ∧ v.node source = some o ∧
    Arrays.lengthOf o = some (n,w) ∧ Arrays.Element o n w (indexKey i) (fields getter config) z ∧
    t = v.setNode source z

theorem installed {h t i getter config} (ok : install h i getter config = some t) :
    Installed h i getter config t := by
  obtain ⟨⟨result,v⟩,got,rest⟩ := unpack ok
  cases result with
  | normal d =>
    obtain ⟨_,test,rest⟩ := unpack rest
    have eq : d = fields getter config := of_decide_eq_true (guarded test)
    subst d
    obtain ⟨o,node,rest⟩ := unpack rest
    obtain ⟨⟨n,w⟩,size,rest⟩ := unpack rest
    obtain ⟨z,defined,done⟩ := unpack rest
    cases done
    exact ⟨v,o,n,w,z,Properties.convert_iff.mp got,node,size,Arrays.element_iff.mp defined,rfl⟩
  | _ => cases rest

theorem setup {p : Program} {h} (ok : p.setup = some h) :
    ∃ t, Installed p.begin p.defs.fixed control false t ∧
      Installed t p.defs.trigger expected true h := by
  obtain ⟨_,first,last⟩ := unpack ok
  exact ⟨_,installed first,installed last⟩
end JsProof.Test262.ArrayBarrier
