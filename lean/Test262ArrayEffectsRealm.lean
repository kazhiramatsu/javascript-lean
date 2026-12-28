import Test262ArrayEffectsRead

/-!
Compute named property keys on the actual receiver. The string i,
the Boolean key true and non_index_property are ordinary names,
different from length and every array index.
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
def other := key "non_index_property"

def Input.object : Input → Object
  | .listed _ xs _ => literal xs
  | .ordinary entries extra n =>
    let o := IteratorCells.sized n entries
    match extra with
    | none => o
    | some v => o.put other (.fresh (.primitive v))

def Input.extra : Input → List (Extra × Datum)
  | .listed _ _ more => more
  | .ordinary .. => []

def Input.length : Input → Nat
  | .listed _ xs _ => xs.length
  | .ordinary _ _ n => n

def install : Variables → Object → Object
  | [],o => o
  | (x,d)::vs,o => install vs (variableSlot o (key x) (.primitive d))

def Program.globals (p : Program) : Object :=
  let g := variableSlot plain (key "callbackfn") (.object mapFn)
  install p.vars (variableSlot g (key p.input.name) (.object source))

def Program.base (p : Program) : Memory :=
  ArrayPrepare.installed p.method p.input.object plain p.globals

def prepare (h : Memory) : List (Extra × Datum) → Option Memory
  | [] => some h
  | (a,d)::xs => do
    let u ← setValue h source a.prop (.primitive d)
    prepare u xs

inductive Added : Memory → List (Extra × Datum) → Memory → Prop where
  | done : Added h [] h
  | set {a : Extra} : Set IteratorCells.invoke h source a.prop (.primitive d) (.object source)
      h.nodes.length (.normal true,t) → Added t xs u → Added h ((a,d)::xs) u

theorem prepared {h xs t} (ok : prepare h xs = some t) : Added h xs t := by
  induction xs generalizing h with
  | nil => cases ok; exact .done
  | cons head xs ih =>
    obtain ⟨_,_⟩ := head
    obtain ⟨_,stored,tail⟩ := unpack ok
    exact .set (assigned stored) (ih tail)

theorem other_exact :
    other.arrayIndex = none ∧ other ≠ lengthKey := ⟨rfl,by decide⟩

theorem Extra.excluded (a : Extra) : a.prop.arrayIndex = none ∧ a.prop ≠ lengthKey := by
  cases a <;> exact ⟨rfl,by decide⟩

theorem no_alias {n : Nat} (small : n < Arrays.maxLength) (a : Extra) :
    a.prop ≠ indexKey n ∧ other ≠ indexKey n := by
  have exactKey := Arrays.indexKey_parses small
  constructor
  · intro equal
    rw [← equal,a.excluded.1] at exactKey
    cases exactKey
  · intro equal
    rw [← equal,other_exact.1] at exactKey
    cases exactKey

theorem constructed (name : String) (xs : IteratorCells.Elements) (more)
    (small : xs.length ≤ Arrays.maxLength) :
    Arrays.literal (some arrayProto) (xs.map fun v => v.map Value.primitive) =
      some (Input.listed name xs more).object := by
  rw [Arrays.literal,List.length_map,ite_eq_left small]
  rfl

def Program.lookup (p : Program) (h : Memory) : Bool :=
  if p.input.ordinaryCall then
    checkedField h arrayCtor (key "prototype") (.object arrayProto) &&
      ArrayPrepare.available p.method h arrayProto && checkedField h methodId (key "call") (.object ArrayPrepare.callId)
  else ArrayPrepare.available p.method h source

def Program.setup (p : Program) : Option Memory := do
  guard (decide (p.input.length ≤ 32))
  let h ← prepare p.base p.input.extra
  guard (p.lookup h)
  return h

theorem starts {p : Program} {h} (ok : p.setup = some h) :
    p.input.length ≤ 32 ∧ Added p.base p.input.extra h ∧ p.lookup h = true := by
  obtain ⟨_,size,rest⟩ := unpack ok
  obtain ⟨_,added,rest⟩ := unpack rest
  obtain ⟨_,found,eq⟩ := unpack rest
  cases eq
  exact ⟨of_decide_eq_true (guarded size),prepared added,guarded found⟩
end JsProof.Test262.ArrayEffects
