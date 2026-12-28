import Test262ArrayFlatProxyHooks

/-!
ArraySpeciesCreate gets constructor from the outer proxy. Child frames
only test IsArray and read length before visiting their indices. No
observable trap is synthesized for testing array identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatProxy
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
open ArrayFlatSpecies.Read (arrayTerm)

def Links.species (p : Links) : ArraySpecies.Ops State :=
  {ArrayFlat.species with
    isArray := p.brand
    get := fun h i k =>
      p.get h i (if k = ArraySpecies.speciesKey then IteratorCells.speciesKey else k)}

def fn := IteratorCells.Id.mapFn

def identity (h : Memory) (arg : ArrayCallback.Invocation) : Option Reply := do
  guard (decide (arg.callback = .object fn))
  let [x,_,.object _] := arg.args | none
  return (.normal x,h)

def Links.ops (p : Links) : Objects.ArrayFlat.Ops State :=
  let a := ArrayFlat.engine .empty
  { isArray := p.brand
    callback := {a.callback with
      base := {a.callback.base with get:=p.get,has:=p.has}
      allocate := ArraySpecies.create p.species
      invoke := identity}}

def Task.mapped : Task → Bool
  | .identity => true
  | _ => false

def Task.request : Task → Objects.ArrayFlat.Request
  | .flat n => ⟨.flat (num n),.object outer⟩
  | .identity => ⟨.flatMap (.object fn) .undef,.object outer⟩

def slot (h : Memory) :=
  let binding := plain.put (key "tier2") (.data (.object inner) false false false)
  h.setNode global binding

def start := base.setNode fn ArrayAt.fn

theorem available (m : Bool) :
    ArrayFlat.HasMethod start m (ascii "function") ∧
      Reads start (ArrayFlat.fn m) (key "call") (.object callId) := by
  cases m <;> exact ⟨ArrayFlat.available rfl,checked_get rfl⟩

def array (h : Memory) (x : Term) : Option (ObjectId × Memory) := do
  let (.object i,t) ← x.one false h | none
  guard (t.extra.destinations.contains i)
  return (i,t)

def Program.setup (p : Program) : Option (Links × Memory) := do
  let (second,t) ← array start p.inner
  let (first,u) ← array (slot t) p.outer
  let links : Links := ⟨first,second⟩
  guard (decide (first ≠ second ∧ links.link u first = .ordinary ∧
    links.link u second = .ordinary))
  guard (ArrayFlat.checkMethod u p.task.mapped (ascii "function"))
  guard (checkedField u (ArrayFlat.fn p.task.mapped) (key "call") (.object callId))
  return (links,u)

def Program.Prepared (p : Program) (links : Links) (u : Memory) :=
  (∃ t, array start p.inner = some (links.innerTarget,t) ∧
      array (slot t) p.outer = some (links.outerTarget,u)) ∧
  links.outerTarget ≠ links.innerTarget ∧
  links.link u ArrayFlatProxy.outer = .live links.outerTarget handler ∧
  links.link u ArrayFlatProxy.inner = .live links.innerTarget handler ∧
  links.link u links.outerTarget = .ordinary ∧ links.link u links.innerTarget = .ordinary ∧
  ArrayFlat.HasMethod u p.task.mapped (ascii "function") ∧
  Reads u (ArrayFlat.fn p.task.mapped) (key "call") (.object callId)

theorem prepared {p : Program} {links u} (ok : p.setup = some (links,u)) :
    p.Prepared links u := by
  obtain ⟨⟨j,t⟩,second,ok⟩ := unpack ok
  obtain ⟨⟨i,_⟩,first,ok⟩ := unpack ok
  obtain ⟨_,id,ok⟩ := unpack ok
  obtain ⟨_,method,ok⟩ := unpack ok
  obtain ⟨_,direct,ok⟩ := unpack ok
  cases ok
  obtain ⟨diff,one,two⟩ := of_decide_eq_true (guarded id)
  exact ⟨⟨t,second,first⟩,diff,rfl,rfl,one,two,
    ArrayFlat.available (guarded method),checked_get (guarded direct)⟩

def observe (h : Memory) (log : Nat) (xs : Term) : Option Memory := do
  let (want,t) ← xs.one false h
  guard (ArrayFlat.compare t (.object log) want)
  return t

def Observed (h : Memory) (log : Nat) (xs : Term) (t : Memory) :=
  ∃ want, xs.one false h = some (want,t) ∧ ArrayFlat.EqualElements t (.object log) want

theorem observed {h log xs t} (ok : observe h log xs = some t) : Observed h log xs t := by
  obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
  obtain ⟨_,checked,ok⟩ := unpack ok
  cases ok
  exact ⟨_,made,ArrayFlat.compared (guarded checked)⟩

def Program.run (p : Program) : Option Memory := do
  let (links,h) ← p.setup
  let (.normal _,t) ← Objects.ArrayFlat.invoke links.ops 32 12 h p.task.request | none
  guard (decide (t.extra.bad = false))
  let u ← observe t getLog p.gets
  observe u hasLog p.checks

def Program.Completed (p : Program) (z : Memory) :=
  ∃ links h v t u, p.Prepared links h ∧
    Objects.ArrayFlat.Executes links.ops 32 12 h p.task.request (.normal v,t) ∧
    t.extra.bad = false ∧ Observed t getLog p.gets u ∧ Observed u hasLog p.checks z

theorem complete {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨⟨links,h⟩,setup,ok⟩ := unpack ok
  obtain ⟨⟨status,t⟩,done,ok⟩ := unpack ok
  cases status with
  | normal v =>
    obtain ⟨_,checked,ok⟩ := unpack ok
    obtain ⟨u,gets,has⟩ := unpack ok
    exact ⟨links,h,v,t,u,prepared setup,Objects.ArrayFlat.invoke_iff.mp done,
      of_decide_eq_true (guarded checked),observed gets,observed has⟩
  | _ => cases ok
end JsProof.Test262.ArrayFlatProxy
