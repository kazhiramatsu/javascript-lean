import Test262ArrayFlatProxySyntax

/-!
The key observations are real arrays. Push resolves the inherited method,
updates the current array and returns before each operation on the target.
Keys retain their String or Symbol identity through both trap arguments.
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

def getLog := 31
def hasLog := 32
def getTrap := 33
def hasTrap := 34
def reflect := 35
def reflectGet := 36
def reflectHas := 37
def handler := expected
def outer := source
def inner := control
def methodSlot (o : Object) (name : String) (f : Nat) :=
  o.put (key name) (.data (.object f) true false true)

def handlerObject :=
  (plain.put (key "get") (.fresh (.object getTrap))).put (key "has") (.fresh (.object hasTrap))
def reflectObject := methodSlot (methodSlot plain "get" reflectGet) "has" reflectHas

def base : Memory :=
  let a := methodSlot ArrayFlat.parent "push" pushId
  let h := (ArrayFlat.initial.setNode arrayProto a).setNode handler handlerObject
  {h with nodes:=h.nodes ++ [literal [],literal [],ArrayAt.fn,ArrayAt.fn,reflectObject,
    ArrayAt.fn,ArrayAt.fn]}

theorem installed :
    base.node getLog = some (literal []) ∧ base.node hasLog = some (literal []) ∧
    base.node handler = some handlerObject ∧ base.node reflect = some reflectObject ∧
    base.node getTrap = some ArrayAt.fn ∧ base.node hasTrap = some ArrayAt.fn ∧
    base.node reflectGet = some ArrayAt.fn ∧ base.node reflectHas = some ArrayAt.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Links where
  outerTarget : ObjectId
  innerTarget : ObjectId

def Links.link (p : Links) (_ : Memory) (i : ObjectId) : Proxies.Link :=
  if i = outer then .live p.outerTarget handler
  else if i = inner then .live p.innerTarget handler
  else .ordinary

def Links.brand (p : Links) (h : Memory) (i : ObjectId) : Option (Outcome State Bool) :=
  match p.link h i with
  | .ordinary => ArrayFlat.isArray h i
  | .revoked => some (.typeError,h)
  | .live target _ =>
    if p.link h target = Proxies.Link.ordinary then ArrayFlat.isArray h target else none

theorem transparent {p : Links} {h i target} (live : p.link h i = .live target handler)
    (ordinary : p.link h target = .ordinary) :
    p.brand h i = ArrayFlat.isArray h target := by
  rw [Links.brand,live]
  exact ite_eq_left ordinary

def value := Proxies.Presence.keyValue

def append (i : Nat) (h : Memory) (k : Key) : Option Memory := do
  guard (checkedField h i (key "push") (.object pushId))
  let (.normal _,t) ← ArrayUpdate.invoke IteratorMutate.edit h (push i [value k]) 2 | none
  return t

def Appended (i : Nat) (h : Memory) (k : Key) (t : Memory) :=
  Reads h i (key "push") (.object pushId) ∧
    ∃ n v, ArrayUpdate.Executes IteratorMutate.edit h (push i [value k]) (.normal v,t) n ∧ n ≤ 2

theorem appended {i h k t} (ok : append i h k = some t) : Appended i h k t := by
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨⟨status,_⟩,ran,ok⟩ := unpack ok
  cases status with
  | normal =>
    cases ok
    obtain ⟨_,steps,room⟩ := ArrayUpdate.invoke_iff.mp ran
    exact ⟨checked_get (guarded seen),_,_,steps,room⟩
  | _ => cases ok

def fromKey : V → Option Key
  | .primitive (.text s) => some (.string s)
  | .symbol i => some (.symbol i)
  | _ => none

theorem same_key (k : Key) : fromKey (value k) = some k := by
  cases k <;> rfl

def getBody (h : Memory) (target : Nat) (k : Key) (r : V) : Option Reply := do
  let t ← append getLog h k
  guard (checkedField t reflect (key "get") (.object reflectGet))
  Objects.get IteratorCells.invoke t target k r t.nodes.length

def hasBody (h : Memory) (target : Nat) (k : Key) : Option Reply := do
  let t ← append hasLog h k
  guard (checkedField t reflect (key "has") (.object reflectHas))
  let hit ← search t target k t.nodes.length
  return (.normal (flag hit.isSome),t)

theorem get_forwarded {h i k r z} (ok : getBody h i k r = some z) :
    ∃ t, Appended getLog h k t ∧ Reads t reflect (key "get") (.object reflectGet) ∧
      Get IteratorCells.invoke t i k r t.nodes.length z := by
  obtain ⟨t,push,ok⟩ := unpack ok
  obtain ⟨_,seen,hit⟩ := unpack ok
  exact ⟨t,appended push,checked_get (guarded seen),get_iff.mpr hit⟩

theorem has_forwarded {h i k z} (ok : hasBody h i k = some z) :
    ∃ t hit, Appended hasLog h k t ∧ Reads t reflect (key "has") (.object reflectHas) ∧
      Search t i k t.nodes.length hit ∧ z = (.normal (flag hit.isSome),t) := by
  obtain ⟨t,push,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨hit,found,eq⟩ := unpack ok
  cases eq
  exact ⟨t,hit,appended push,checked_get (guarded seen),search_iff.mpr found,rfl⟩
end JsProof.Test262.ArrayFlatProxy
