import Test262IteratorSurface
import Test262PrimitiveConstructRun
import Test262SymbolPool
import ObjectBoundForward

/-! Validation, argument failures and empty input. A call to a
dormant callback or the user class's next method is marked invalid
instead of being treated as a TypeError witnessed by the Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInputs
open Objects
open GeneratorMeta (V key)
open IteratorTrace (Memory Cell Response data stuck root)
open IteratorPlan (iterProto iterCtor hidden Method)
open IteratorSurface (intrinsic)
open Keyed.Constructor (nextKey)

def callback := intrinsic.nodes.length
def userNext := callback + 1
def start : Memory :=
  let fn := IteratorShape.ordinaryFunction
  ((intrinsic.allocate fn).2.allocate fn).2

def poison (i : ObjectId) := i == callback || i == userNext
def ordinary := IteratorShape.ordinary
def hooks : Assignment.Closing.Hooks Cell :=
  ⟨fun i v args h => if poison i then stuck h else IteratorStream.call ordinary i v args h,
    fun h i => poison i || IteratorStream.callable ordinary h i⟩

def context : Iteration.Guard.Context Cell := {IteratorStream.context ordinary with hooks := hooks}

theorem silent {i v args h}
    (valid : (data (hooks.call i v args h).2).invalid = false) :
    poison i = false ∧ hooks.call i v args h = IteratorStream.call ordinary i v args h := by
  cases eq : poison i with
  | true => dsimp only [hooks] at valid; rw [eq] at valid; cases valid
  | false => exact ⟨rfl,by dsimp only [hooks]; rw [eq]; rfl⟩

theorem callable (h : Memory) :
    context.callable h (.object callback) = true ∧ hooks.callable h userNext = true := ⟨rfl,rfl⟩

def classObject (h : Memory) : Option (V × Memory) := do
  let (cls,t) ← IteratorShape.derive h
  let parent ← IteratorShape.readPrototype t cls
  let p ← t.node parent
  let ready := t.setNode parent (p.put nextKey (hidden userNext))
  let (.normal v,u) ← IteratorShape.construct ready (some cls) | none
  return (v,u)

theorem class_created {h v u} (ok : classObject h = some (v,u)) :
    ∃ cls t parent p, IteratorShape.Derived h cls t ∧
      Get hooks.call t cls (key "prototype") (.object cls) t.nodes.length
        (.normal (.object parent),t) ∧
      t.node parent = some p ∧ IteratorShape.construct
        (t.setNode parent (p.put nextKey (hidden userNext))) (some cls) = some (.normal v,u) := by
  obtain ⟨⟨cls,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨parent,proto,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨p,node,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨q,w⟩,constructed,eq⟩ := Assign.bind_some_iff.mp tail
  cases q with
  | normal =>
    cases eq
    exact ⟨cls,t,parent,p,IteratorShape.derived_iff.mp made,
      IteratorShape.readPrototype_ok proto hooks.call,node,constructed⟩
  | _ => cases eq

inductive Local where
  | none | array | custom
  deriving Repr, Lean.ToExpr

structure State where
  heap : Memory
  localValue : Option V := none
  symbols : Symbols.Pool := []

def emptyIterator (h : Memory) := IteratorStream.create h IteratorStream.listProto []

def beginScript : Local → Option State
  | .none => some ⟨start,none,[]⟩
  | .array =>
    let (v,t) := emptyIterator start
    some ⟨t,some v,[]⟩
  | .custom => do
    let (v,t) ← classObject start
    return ⟨t,some v,[]⟩

theorem from_array {h v t} (ok : emptyIterator h = (v,t)) :
    ∃ i, v = .object i ∧ h.node i = none ∧ t.node i = some {prototype := some IteratorStream.listProto} ∧
      (data t).sequences.lookup i = some [] := IteratorStream.created ok

end JsProof.Test262.IteratorInputs
