import Test262IteratorBooleanRealm

/-!
Use the full callback evaluator with zero trace budget. The
zero-length theorem applies for every larger budget and either
primitive value. Use the actual slice and splice schedule including
the writes to the array and, for splice only, the wrapper.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBoolean
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open Assign (lengthKey)
open KeyedTable.Read (Reader take word datum)
open IteratorCopy.Read (endAssertion)
open IteratorCells (Memory State)
open IteratorCells.Read (value)

def cb : ArrayCallback.Ops State where
  base := base
  callable _ x := decide (x = callback)
  invoke _ _ := none
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine

def req (m : ArrayCallback.Method) (b : Bool) (seed : Option Datum) :
    ArrayCallback.Request := ⟨m,receiver b,callback,seed.map Value.primitive⟩

def start (m : ArrayCallback.Method) (b : Bool) (seed : Option Datum) :
    ArrayCallback.Loop State :=
  ⟨cb,req m b seed,4,0,(m.allocation 0).map fun _ => 5⟩

def after (m : ArrayCallback.Method) (b : Bool) : Memory :=
  if (m.allocation 0).isSome then fresh b else wrap b

theorem prepared (m : ArrayCallback.Method) (b : Bool) (seed : Option Datum) :
    ArrayCallback.prepare cb initial (req m b seed) =
      some (.normal (start m b seed),after m b) := by
  cases m <;> rfl

theorem no_calls (m : ArrayCallback.Method) (b : Bool) (seed : Option Datum) (budget : Nat) :
    let q := start m b seed
    ArrayCallback.run cb initial (req m b seed) budget =
      some ⟨q.finish q.begin,after m b,[]⟩ :=
  ArrayCallback.empty (prepared m b seed) rfl

theorem seed_kept (m : ArrayCallback.Method) (b : Bool) (x : Datum) (fold : m.folds = true) :
    ArrayCallback.invoke cb initial (req m b (some x)) 0 = some (.normal (.primitive x),wrap b) := by
  cases m <;> cases fold <;> rfl

def put (h : Memory) (i : ObjectId) (k : Key) (x : V) :
    Option (Outcome State Unit) := do
  if i = 4 then
    let r ← strictSet call h i k x (.object i) h.nodes.length
    return Outcome.map (fun _ => ()) r
  guard (decide (i = 5 ∧ k = lengthKey))
  let .primitive (.number n) := x | none
  ArrayFrom.arrayLength h i (← Arrays.asLength n)

def edit : ArrayEdit.Ops State where
  base := base
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine
  put := put
  erase _ _ _ := none

def cut (m : ArrayEdit.Method) (b : Bool) : ArrayUpdate.Request :=
  ⟨.cut m,receiver b,[]⟩

def written (b : Bool) : Memory :=
  let wrapper : Object := {prototype:=some 1}
  (fresh b).setNode 4 (wrapper.put lengthKey (.fresh (ArrayFrom.index 0)))

theorem store_length (b : Bool) :
    Set call (fresh b) 4 lengthKey (ArrayFrom.index 0) (.object 4) (fresh b).nodes.length
      (.normal true,written b) :=
  set_iff.mpr rfl

set_option exponentiation.threshold 4096 in
theorem cut_trace (b : Bool) :
    ArrayUpdate.Executes edit initial (cut .slice b) (.normal (.object 5),fresh b) 1 ∧
    ArrayUpdate.Executes edit initial (cut .splice b) (.normal (.object 5),written b) 2 := by
  constructor
  · exact .ready (p:=.cut ⟨.slice,4,5,0,0,0,[]⟩) (t:=fresh b)
      (tr:=⟨.normal (),fresh b,[.resize 5 0]⟩) rfl (ArrayEdit.perform_iff.mp rfl)
  · exact .ready (p:=.cut ⟨.splice,4,5,0,0,0,[]⟩) (t:=fresh b)
      (tr:=⟨.normal (),written b,[.resize 5 0,.resize 4 0]⟩) rfl (ArrayEdit.perform_iff.mp rfl)
end JsProof.Test262.IteratorBoolean
