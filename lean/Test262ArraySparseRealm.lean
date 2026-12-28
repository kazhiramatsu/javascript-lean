import Test262ArraySparseItems

/-!
Reserve the array's identity before evaluating its items. A subsequent
write past its length uses the array exotic data path. The fresh
realm has no inherited setters or indexed properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
def calledKey := key "bCalled"
def matchedKey := key "bPar"
def seedKey := key "initialValue"

def Body.variables : Body → Object
  | .arity .. => plain
  | .identity x => variableSlot (variableSlot plain matchedKey (flag x.oldMatch))
      calledKey (flag x.oldCall)
  | .fold start d .. =>
    let o := start.elim plain (fun b => variableSlot plain (key "bParCorrect") (flag b))
    d.elim o (fun v => variableSlot o seedKey (.primitive v))

def Body.initial : Body → Option Datum
  | .fold _ d .. => d
  | _ => none

def empty (m : Method) (g : Object) :=
  installed m (literal []) plain g

def grow (o : Object) (n i : Nat) (d : Datum) : Option Object := do
  guard (decide (n ≤ i ∧ i < Arrays.maxLength))
  let (true,after) := Arrays.writeElement o n true (indexKey i) (.primitive d) | none
  return after

def Input.make (data : Input) (h : Memory) : Option Memory := do
  let (vs,t) := values h data.items
  let o ← Arrays.literal (some arrayProto) (vs.map some)
  match data.extra with
  | none => return t.setNode source o
  | some (i,d) => return t.setNode source (← grow o vs.length i d)

def Input.size (data : Input) :=
  match data.extra with
  | none => data.items.length
  | some (i,_) => i + 1

def Input.schedule (data : Input) :=
  let prefixKeys := List.range data.items.length
  match data.extra with
  | none => prefixKeys
  | some (i,_) => prefixKeys ++ [i]

def Program.setup (p : Program) :=
  p.input.make (empty p.method p.body.variables)

variable {o z : Object} {n i : Nat} {d : Datum}

theorem grown (before : Arrays.lengthOf o = some (n,true)) (ok : grow o n i d = some z) :
    n ≤ i ∧ i < Arrays.maxLength ∧ Arrays.lengthOf z = some (i+1,true) ∧
      z.own (indexKey i) = o.replacement (indexKey i) (.primitive d) := by
  obtain ⟨_,bound,rest⟩ := unpack ok
  obtain ⟨large,small⟩ := of_decide_eq_true (guarded bound)
  cases eq : Arrays.writeElement o n true (indexKey i) (.primitive d) with
  | mk flag after =>
    cases flag <;> rw [eq] at rest <;> cases rest
    have index := Arrays.indexKey_parses small
    have final := Arrays.write_length (Arrays.indexKey_not_length small) before eq
    rw [ite_eq_left (Arrays.eligible_iff.mpr ⟨_,index,large⟩),index] at final
    exact ⟨large,small,final,Arrays.write_readback eq⟩

def Prepared (data : Input) (h t : Memory) : Prop :=
  ∃ vs u o z, Produced h data.items vs u ∧
    Arrays.literal (some arrayProto) (vs.map some) = some o ∧
    Arrays.lengthOf z = some (data.size,true) ∧ t.node source = some z ∧
    (match data.extra with
     | none => z = o
     | some (i,d) => grow o vs.length i d = some z)

theorem prepared {p : Program} {t} (ok : p.setup = some t) :
    Prepared p.input (empty p.method p.body.variables) t := by
  let h := empty p.method p.body.variables
  let items := values h p.input.items
  have given : Produced h p.input.items items.1 items.2 := constructed _ _
  have src : h.node source = some (literal []) :=
    (ArrayPrepare.installed_shape ..).1
  have kept := given.preserves src
  obtain ⟨o,made,rest⟩ := unpack ok
  have old := (Arrays.literal_length made).1
  rw [List.length_map] at old
  cases extra : p.input.extra with
  | none =>
    rw [extra] at rest
    cases rest
    refine ⟨items.1,items.2,o,o,given,made,?_,Heap.node_setNode kept _,?_⟩
    · rw [Input.size,extra,← given.length]
      exact old
    · rw [extra]
  | some pair =>
    obtain ⟨i,d⟩ := pair
    rw [extra] at rest
    obtain ⟨z,put,last⟩ := unpack rest
    cases last
    refine ⟨items.1,items.2,o,z,given,made,?_,Heap.node_setNode kept _,?_⟩
    · rw [Input.size,extra]
      exact (grown old put).2.2.1
    · rw [extra]; exact put
end JsProof.Test262.ArraySparse
