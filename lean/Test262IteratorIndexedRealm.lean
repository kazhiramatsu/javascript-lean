import Test262IteratorIndexedRead

/-!
Extend the existing Array iterator realm with keys, entries and
push. The array iterator slot belongs to the allocated receiver.
The earlier model of the holder and its parent remains unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

def base := ArrayIterator.Context.bare
def arrayProto : ObjectId := 1
def layout : Indexed.Layout := ⟨0,arrayProto⟩
def keysId := base.world.nodes.length
def entriesId := keysId+1
def pushId := keysId+2

def Method.id : Method → ObjectId
  | .values | .symbol => base.valuesId
  | .entries => entriesId
  | .keys => keysId

def initial : World :=
  let a := (base.arrayPrototype.put (key "keys") (link keysId)).put (key "entries") (link entriesId)
  let h := base.world.setNode arrayProto (a.put (key "push") (link pushId))
  let f := proto base.kind.functionPrototype
  {h with nodes := h.nodes ++ [f,f,f]}

theorem installed (m : Method) :
    Get getter initial arrayProto m.property (.object arrayProto) 1
      (.normal (.object m.id),initial) ∧
    Get getter initial m.id (key "call") (.object m.id) 2
      (.normal (.object StringIteration.call.id),initial) ∧
    initial.node base.owner = some base.holder ∧
    initial.node base.nextId = some (IteratorObjects.method base.kind.functionPrototype) := by
  cases m <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

theorem shared :
    Method.symbol.id = Method.values.id ∧
    Get getter initial base.kind.globalId (key "Symbol") (.object base.kind.globalId) 1
      (.normal (.object base.kind.symbolId),initial) ∧
    Get getter initial base.kind.symbolId (key "iterator") (.object base.kind.symbolId) 1
      (.normal (.symbol Symbols.Constant.iterator.id),initial) ∧
    Lineage.objectGet StringCreation.boxes initial (.object base.owner) =
      some (.normal (.object base.kind.base),initial) :=
  ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

def resolves (h : World) (owner : ObjectId) (m : Method) : Bool :=
  decide (staticRead h owner m.property = some (.object m.id))

def loan (h : World) (m : Method) : Bool :=
  resolves h arrayProto m &&
    decide (staticRead h m.id (key "call") = some (.object StringIteration.call.id))

theorem method_read {h i m} (ok : resolves h i m = true) :
    Get getter h i m.property (.object i) h.nodes.length (.normal (.object m.id),h) :=
  IteratorPlan.static_get (of_decide_eq_true ok) _

theorem loaned {h m} (ok : loan h m = true) :
    Get getter h arrayProto m.property (.object arrayProto) h.nodes.length (.normal (.object m.id),h) ∧
    Get getter h m.id (key "call") (.object m.id) h.nodes.length
      (.normal (.object StringIteration.call.id),h) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨method_read a,IteratorPlan.static_get (of_decide_eq_true b) _⟩

def array (h : World) (vs : List Datum) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some arrayProto) (vs.map (fun x => some (Value.primitive x)))
  return h.allocate o

theorem allocated {h vs i t} (ok : array h vs = some (i,t)) :
    ∃ o, Arrays.literal (some arrayProto) (vs.map (fun x => some (Value.primitive x))) = some o ∧
      h.node i = none ∧ t.node i = some o ∧ t.extra = h.extra := by
  obtain ⟨o,lit,eq⟩ := unpack ok
  cases eq
  exact ⟨_,lit,h.allocate_fresh o,h.node_allocate _,rfl⟩

abbrev Level := Indexed.World StringScripts.State
structure State where
  src : ObjectId
  id : ObjectId
  active : Level
  result : Option ObjectId := none

def install (h : World) (a : ObjectId) (k : Indexed.Kind) : State :=
  let (i,t) := h.allocate (proto base.owner)
  ⟨a,i,Indexed.start t a k,none⟩

def invoke (h : World) (borrow : Bool) (a : ObjectId) (m : Method) : Option State := do
  guard (if borrow then loan h m else resolves h a m)
  let (.normal i,t) ← Lineage.coerce StringCreation.boxes h (.object a) | none
  return install t i m.kind

theorem invoked {h borrow a m s} (ok : invoke h borrow a m = some s) :
    (if borrow then loan h m else resolves h a m) = true ∧
    Lineage.coerce StringCreation.boxes h (.object a) = some (.normal a,h) ∧
    s = install h a m.kind ∧ h.node s.id = none ∧ s.active.heap.node s.id = some (proto base.owner) ∧
    accepts s.id (.object s.id) = true ∧ s.active.cursor.index = 0 ∧ s.active.cursor.source = some a := by
  obtain ⟨_,yes,eq⟩ := unpack ok
  change some (install h a m.kind) = some s at eq
  cases eq
  exact ⟨guarded yes,rfl,rfl,h.allocate_fresh (proto base.owner),h.node_allocate _,IteratorObjects.accepts_iff.mpr rfl,rfl,rfl⟩

def begin (vs : List Datum) (m : Method) : Option State := do
  let (a,h) ← array initial vs
  invoke h false a m

def inherited (w : Level) (i : ObjectId) : Bool :=
  decide (staticRead w.heap i nextKey = some (.object base.nextId))

theorem method_found {w i} (ok : inherited w i = true) :
    Get getter w.heap i nextKey (.object i) w.heap.nodes.length (.normal (.object base.nextId),w.heap) :=
  IteratorPlan.static_get (of_decide_eq_true ok) _
end JsProof.Test262.IteratorIndexed
