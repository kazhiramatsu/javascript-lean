import Test262ArrayFlatSpeciesObserve

/-!
Reset calls use genuinely fresh arrays. Getter cases keep one receiver and
replace only its constructor between invocations. Counter reads occur after
an expected exception has completed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

def input (h : Memory) (x : Term) : Option (ObjectId × Memory) := do
  let (.object i,t) ← x.one false h | none
  guard (t.extra.destinations.contains i)
  return (i,t)

def cycle (h : Memory) (i : ObjectId) (v : V) (p : Route) (e : Expected) :
    Option Memory := do
  let t ← setValue h i ArraySpecies.ctorKey v
  let out ← p.run t i
  e.check i out

def Cycle (h : Memory) (i : ObjectId) (v : V) (p : Route) (e : Expected) (z : Memory) :=
  ∃ t out, Objects.Set IteratorCells.invoke h i ArraySpecies.ctorKey v (.object i)
    h.nodes.length (.normal true,t) ∧ p.Ran t i out ∧ e.Holds i out z

theorem cycled {h i v p e z} (ok : cycle h i v p e = some z) : Cycle h i v p e z := by
  obtain ⟨_,set,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  exact ⟨_,_,assigned set,ran done,correct ok⟩

def reset (h : Memory) (x : Term) (e : Expected) : Option Memory := do
  let (i,t) ← input h (.array .nil)
  let (v,u) ← x.one false t
  cycle u i v (direct false) e

def Reset (h : Memory) (x : Term) (e : Expected) (z : Memory) :=
  ∃ i t v u, input h (.array .nil) = some (i,t) ∧ x.one false t = some (v,u) ∧
    Cycle u i v (direct false) e z

theorem reset_ok {h x e z} (ok : reset h x e = some z) : Reset h x e z := by
  obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
  exact ⟨_,_,_,_,made,read,cycled ok⟩

def resets (h : Memory) (last want : Term) : List Term → Option Memory
  | [] => reset h last (.array want)
  | x::xs => (reset h x (.fails false)).bind fun t => resets t last want xs

inductive Resets (last want : Term) : Memory → List Term → Memory → Prop where
  | done : Reset h last (.array want) t → Resets last want h [] t
  | next : Reset h x (.fails false) t → Resets last want t xs z → Resets last want h (x::xs) z

theorem resets_ok {h last want xs z} (ok : resets h last want xs = some z) :
    Resets last want h xs z := by
  induction xs generalizing h with
  | nil => exact .done (reset_ok ok)
  | cons x xs ih =>
    obtain ⟨_,done,ok⟩ := unpack ok
    exact .next (reset_ok done) (ih ok)

def Getter.route (g : Getter) : Route := ⟨true,g.body,none⟩

def Getter.run (first : Bool) (i : ObjectId) (h : Memory) (g : Getter) := do
  let t ← ArrayFlat.writeVar h first "called" (num g.start)
  let (owner,u) := t.allocate holder
  let z ← cycle u i (.object owner) g.route g.expect
  guard (checkedField z global (key "called") (num g.count))
  return z

def Getter.Done (first : Bool) (i : ObjectId) (h : Memory) (g : Getter) (z : Memory) :=
  ∃ t owner u, ArrayFlat.IsWrite h first "called" (num g.start) t ∧
    t.allocate holder = (owner,u) ∧ t.node owner = none ∧
    Cycle u i (.object owner) g.route g.expect z ∧
    Reads z global (key "called") (num g.count)

theorem getter_ok {first i h g z} (ok : Getter.run first i h g = some z) :
    Getter.Done first i h g z := by
  obtain ⟨t,init,ok⟩ := unpack ok
  obtain ⟨_,ran,ok⟩ := unpack ok
  obtain ⟨_,count,ok⟩ := unpack ok
  cases ok
  exact ⟨t,_,_,ArrayFlat.written init,rfl,t.allocate_fresh holder,cycled ran,
    checked_get (guarded count)⟩

def sequence (first : Bool) (i : ObjectId) (h : Memory) : List Getter → Option Memory
  | [] => some h
  | g::gs => (g.run first i h).bind fun t => sequence false i t gs

inductive Sequence (i : ObjectId) : Bool → Memory → List Getter → Memory → Prop where
  | nil : Sequence i first h [] h
  | cons : Getter.Done first i h g t → Sequence i false t gs z → Sequence i first h (g::gs) z

theorem sequence_ok {first i h gs z} (ok : sequence first i h gs = some z) :
    Sequence i first h gs z := by
  induction gs generalizing h first with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,done,ok⟩ := unpack ok
    exact .cons (getter_ok done) (ih ok)

def getters (items want : Term) (gs : List Getter) := do
  let (i,h) ← input initial items
  let (owner,t) := h.allocate plain
  let u ← cycle t i (.object owner) (direct true) (.array want)
  sequence true i u gs

def Getters (items want : Term) (gs : List Getter) (z : Memory) :=
  ∃ i h owner t u, input initial items = some (i,h) ∧ h.allocate plain = (owner,t) ∧
    Cycle t i (.object owner) (direct true) (.array want) u ∧ Sequence i true u gs z

theorem getters_ok {items want gs z} (ok : getters items want gs = some z) :
    Getters items want gs z := by
  obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  exact ⟨_,_,_,_,_,made,rfl,cycled done,sequence_ok ok⟩
end JsProof.Test262.ArrayFlatSpecies
