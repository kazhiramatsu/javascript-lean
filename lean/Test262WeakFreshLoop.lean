import Test262WeakFreshRead
import ObjectEnumerateOrdinary
import ObjectIteratorResult

/-!
OrdinaryOwnPropertyKeys, the two projections, CreateArrayFromList,
and the first ArrayIterator next call. The projected iterator state
has index zero. The checked result array has length zero, so completion
is immediate. The loop body and its template are never evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WeakFresh
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WeakLife (Brand Operand proto eval)
open KeyedTable (State verifyRead)
open Weak (Action Frame)
open ObjectBox (World)
open CompoundAccess (plain)

open ObjectBox (functionObject)
open Objects.Enumerate (ordinary ResultArray)

def valuesId := WeakLife.initial.heap.nodes.length
def nextId := valuesId + 1
def iteratorProto := valuesId + 2

def iterKey := Key.symbol Symbols.Constant.iterator.id
def nextKey := key "next"

def initial : State :=
  let (_,u) := WeakLife.initial.heap.allocate (functionObject 0)
  let (_,t) := u.allocate (functionObject 0)
  let (_,h) := t.allocate (KeyedTable.object.put nextKey (ClassDefinition.method nextId))
  let array := (ObjectBox.prototype .array).put iterKey (ClassDefinition.method valuesId)
  {heap := h.setNode ObjectBox.Brand.array.prototype array}

def brand (i : ObjectId) (s : ObjectBox.State) : ObjectBox.State := {s with arrays := i::s.arrays}
def factory : Arrays.Factory ObjectBox.State := ⟨some ObjectBox.Brand.array.prototype,brand⟩
def ops := ordinary factory plain.calls Assign.noBox

def method (symbols : Bool) : Objects.Enumerate.Method := if symbols then .symbols else .names

def exhaust (h : World) (i : ObjectId) : Option World := do
  verifyRead h i iterKey (.object valuesId)
  let (it,t) := h.allocate (Boxing.blank iteratorProto)
  verifyRead t it nextKey (.object nextId)
  verifyRead t i Assign.lengthKey (num 0)
  let (answer,u) := IteratorResult.create t ObjectBox.Brand.ordinary.prototype .undef true
  verifyRead u answer IteratorResult.doneKey (flag true)
  return u

def Exhausted (h : World) (i : ObjectId) (u : World) :=
  ∃ it t answer,
    ClassBoxed.Data h i iterKey (.object valuesId) ∧
    h.allocate (Boxing.blank iteratorProto) = (it,t) ∧
    ClassBoxed.Data t it nextKey (.object nextId) ∧
    ClassBoxed.Data t i Assign.lengthKey (num 0) ∧
    IteratorResult.Created t ObjectBox.Brand.ordinary.prototype .undef true answer u ∧
    ClassBoxed.Data u answer IteratorResult.doneKey (flag true)

def loop (s : State) (owner : String) (symbols : Bool) : Option State := do
  let id ← KeyedTable.bound s owner
  let o ← s.heap.node id
  guard o.properties.isEmpty
  let out ← Objects.Enumerate.run ops s.heap (method symbols) (.object id)
  let .normal i := out.result | none
  let h ← exhaust out.heap i
  return {s with heap := h}

def NoVisits (s : State) (owner : String) (symbols : Bool) (z : State) :=
  ∃ id o out i h, ObjectBox.lookup s.heap owner = some (.object id) ∧
    s.heap.node id = some o ∧ o.properties = [] ∧ o.ownKeys = [] ∧
    Objects.Enumerate.Enumerates ops s.heap (method symbols) (.object id) out ∧
    out.result = .normal i ∧ ResultArray ops out i ∧
    Exhausted out.heap i h ∧ z = {s with heap := h}

theorem exhausted {h i u} (ok : exhaust h i = some u) : Exhausted h i u := by
  obtain ⟨⟨⟩,values,more⟩ := unpack ok
  obtain ⟨⟨⟩,next,more⟩ := unpack more
  obtain ⟨⟨⟩,length,more⟩ := unpack more
  obtain ⟨⟨⟩,done,finish⟩ := unpack more
  cases finish
  exact ⟨_,_,_,KeyedTable.verify_iff.mp values,rfl,KeyedTable.verify_iff.mp next,
    KeyedTable.verify_iff.mp length,IteratorResult.created _ _ _ _,KeyedTable.verify_iff.mp done⟩

theorem own_empty {o : Object} (h : o.properties = []) : o.ownKeys = [] := by
  cases o
  cases h
  rfl

theorem no_visits {s owner symbols z} (ok : loop s owner symbols = some z) :
    NoVisits s owner symbols z := by
  obtain ⟨_,found,more⟩ := unpack ok
  obtain ⟨_,node,more⟩ := unpack more
  obtain ⟨_,empty,more⟩ := unpack more
  obtain ⟨out,ran,more⟩ := unpack more
  have step := Objects.Enumerate.run_iff.mp ran
  have blank := List.isEmpty_iff.mp (guarded empty)
  cases result : out.result with
  | normal i =>
    rw [result] at more
    obtain ⟨_,used,done⟩ := unpack more
    cases done
    exact ⟨_,_,_,_,_,WeakLife.known found,node,blank,own_empty blank,step,result,
      step.array result,exhausted used,rfl⟩
  | _ => rw [result] at more;cases more
end JsProof.Test262.WeakFresh
