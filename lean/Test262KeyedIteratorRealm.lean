import Test262KeyedIteratorSyntax

/-!
Method identities, iterator prototypes and iterator result objects.
Set.keys aliases Set.values. The default iterator aliases entries on a
Map and values on a Set. Function identities belong to the modeled
Realm and never alias a freshly allocated iterator or result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

def first := KeyedTable.realm.nodes.length

def viewIndex : View → Nat
  | .keys => 0 | .values => 1 | .entries => 2

def canonicalView (b : Brand) (v : View) :=
  if b = .set ∧ v = .keys then View.values else v

def method (b : Brand) (v : View) :=
  first + 3*KeyedTable.ordinal b + viewIndex (canonicalView b v)

def nextId (b : Brand) := first + 6 + KeyedTable.ordinal b
def iterProto (b : Brand) := first + 8 + KeyedTable.ordinal b
def sharedProto := first + 10

def defaultView (b : Brand) := if b.paired then View.entries else View.values

def built (i : ObjectId) := Descriptor.data (.object i) true false true

def prototype (b : Brand) :=
  let base := KeyedTable.prototype b
  let o := base.put (key "keys") (built (method b .keys))
  let o := o.put (key "values") (built (method b .values))
  let o := o.put (key "entries") (built (method b .entries))
  o.put (.symbol Symbols.Constant.iterator.id) (built (method b (defaultView b)))

def iteratorPrototype (b : Brand) :=
  (Boxing.blank sharedProto).put (key "next") (built (nextId b))

def realm : World :=
  let nodes := KeyedTable.realm.nodes ++ List.replicate 8 (ObjectBox.functionObject 0) ++
    [iteratorPrototype .map,iteratorPrototype .set,KeyedTable.object]
  let h : World := ⟨nodes,{}⟩
  let h := h.setNode (KeyedTable.proto .map) (prototype .map)
  h.setNode (KeyedTable.proto .set) (prototype .set)

structure Iterator where
  owner : ObjectId
  kind : Brand
  view : View
  cursor : Cursor := .openAt 0
  deriving Repr, Lean.ToExpr

structure State where
  data : KeyedTable.State := {heap := realm}
  iterators : List (ObjectId × Iterator) := []

def State.find (s : State) (i : ObjectId) : Option Iterator :=
  (s.iterators.find? fun e => decide (e.1 = i)).map Prod.snd

def State.store (s : State) (i : ObjectId) (x : Iterator) : State :=
  {s with iterators := (i,x)::s.iterators}

def resultObject (v : V) (done : Bool) : Object :=
  let o := KeyedTable.object.put (key "value") (.fresh v)
  o.put (key "done") (.fresh (flag done))

def result (s : KeyedTable.State) (v : V) (done : Bool) : V × KeyedTable.State :=
  KeyedTable.make s (resultObject v done)

theorem result_shape (v : V) (done : Bool) :
    (resultObject v done).own (key "value") = some (.fresh v) ∧
    (resultObject v done).own (key "done") = some (.fresh (flag done)) := by
  constructor
  · rw [resultObject,Object.own_put_other _ (by decide : key "value" ≠ key "done"),Object.own_put]
  · exact Object.own_put _ _ _

theorem set_alias : method .set .keys = method .set .values ∧
    (prototype .set).own (key "keys") = (prototype .set).own (key "values") := ⟨rfl,rfl⟩

theorem map_distinct : method .map .keys ≠ method .map .values := by decide

theorem stored (s : State) (i : ObjectId) (x : Iterator) :
    (s.store i x).find i = some x := by
  unfold State.store State.find
  dsimp only
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true (rfl : i = i)]
  rfl

theorem other_stored (s : State) (i : ObjectId) (x : Iterator) {j : ObjectId} (diff : i ≠ j) :
    (s.store i x).find j = s.find j := by
  unfold State.store State.find
  dsimp only
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_false diff]
end JsProof.Test262.KeyedIterator
