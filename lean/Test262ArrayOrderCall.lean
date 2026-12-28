import Test262ArrayOrderProbe

/-!
The callback index comes from the actual argument vector. A reverse
countdown marks its entry before comparison and executes postfix
decrement only along the matching path.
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
def compareLast (h : Memory) (failed : Bool) (i : Nat) : Option Reply := do
  let old ← Indexed.read h global lastKey
  if GeneratorMeta.strict old (num i) then return (.normal .undef,(← decrement h).2)
  return (.normal .undef,← setResult h failed)

def runBody (o : Observer) (back : Bool) (h : Memory) (i : Nat) : Option Reply := do
  match o with
  | .keys a m => probe (← bump h a) back m i
  | .countdown _ _ seen failed =>
    let t ← setValue h global seenKey (flag seen)
    compareLast t failed i

def position (fold : Bool) (args : List V) : Option Nat := do
  let xs := if fold then args.tail else args
  let [_,.primitive (.number n),.object i] := xs | none
  guard (decide (i = source))
  return ArraySearch.toLength (ArraySearch.truncate n)

def invoke (p : Program) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object mapFn))
  let i ← position p.method.folds fn.args
  runBody p.observer p.method.descending h i

def ops (p : Program) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with
    invoke := invoke p
    allocate := ArraySpecies.create IteratorMutate.species}

def request (p : Program) : ArrayCallback.Request :=
  ⟨p.method,.object source,.object mapFn,p.argument.map Value.primitive⟩

variable {p : Program} {i : Nat} {a : Init} {m : Monitor} {h t : Memory}
  {v x : V} {out : Reply} {back b f : Bool}

theorem position_exact (v prev : V) (small : i ≤ ArraySearch.limit) :
    position false [v,num i,.object source] = some i ∧
    position true [prev,v,num i,.object source] = some i :=
  ⟨congrArg some (ArraySearch.length_nat small),congrArg some (ArraySearch.length_nat small)⟩

theorem countdown_matches (actual : Indexed.read h global lastKey = some v)
    (yes : GeneratorMeta.strict v (num i) = true)
    (ok : compareLast h f i = some out) :
    ∃ old, decrement h = some (old,out.2) ∧ out.1 = .normal .undef := by
  rw [compareLast,actual] at ok
  dsimp only [Bind.bind, Option.bind] at ok
  rw [yes] at ok
  obtain ⟨⟨_,_⟩,dec,done⟩ := unpack ok
  cases done
  exact ⟨_,dec,rfl⟩

theorem countdown_fails (actual : Indexed.read h global lastKey = some v)
    (no : GeneratorMeta.strict v (num i) = false)
    (ok : compareLast h f i = some out) :
    Set IteratorCells.invoke h global resultKey (flag f) (.object global)
      h.nodes.length (.normal true,out.2) := by
  rw [compareLast,actual] at ok
  dsimp only [Bind.bind,Option.bind] at ok
  rw [no] at ok
  obtain ⟨_,write,done⟩ := unpack ok
  cases done
  exact assigned write

theorem normal_body (ok : runBody (.keys a m) back h i = some out)
    (good : ∀ t, bump h a = some t → missing t m.byType i = some true ∧
      mismatch t back m.byType i = some false) :
    ∃ t, bump h a = some t ∧ Marked t i m.marker out.2 ∧
      missing out.2 m.byType i = some false := by
  obtain ⟨t,count,rest⟩ := unpack ok
  obtain ⟨fresh,gap⟩ := good _ count
  rw [first_visit fresh gap] at rest
  have write := normal_writes rest
  exact ⟨t,count,write,write.visible _⟩
end JsProof.Test262.ArrayOrder
