import Test262RegExpDotTest
import ObjectArrayIteratorBody

/-! The realm has distinct identities for the two regular expressions,
their array, the iterator, and the intrinsic iterator methods. The
array is allocated before its two element expressions. Each item
becomes an own dense data property before iteration begins. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDot
open Objects
open Objects.Iteration
open RegExpCursor (create)
open RegExpMatch (Lookup)
open StringScripts (World proto)
open IteratorObjects (nextKey iteratorKey)
open PrimitiveHome (key)
open BoxedBrand (link)

def owner := RegExpCursor.initial.nodes.length
def valuesId := owner+1
def nextId := owner+2
def layout : Indexed.Layout := ⟨0,1⟩

def initial : World :=
  let arr := proto 0 [(Assign.lengthKey,Arrays.lengthDesc 0 true),
    (key "values",link valuesId),(iteratorKey,link valuesId)]
  let h := RegExpCursor.initial.setNode 1 arr
  let it := proto RegExpIterator.base [(nextKey,link nextId)]
  {h with nodes := h.nodes ++ [it,proto RegExpIterator.functionPrototype,
    IteratorObjects.method RegExpIterator.functionPrototype]}

def buffer (xs : List Objects.Value) := Arrays.build (some 1) xs.length (xs.map some)
def array := initial.allocate (buffer [])
def left (x : Literal) := create x.receiver array.2
def a := array.1 + 1
def b := a + 1
def first (x : Literal) := (left x).2.setNode array.1 (buffer [.object a])
def right (x y : Literal) := create y.receiver (first x)
def items : List Objects.Value := [.object a,.object b]
def source (x y : Literal) := (right x y).2.setNode array.1 (buffer items)
def iterator (x y : Literal) := (source x y).allocate (proto owner)
def method : Lookup := ⟨array.1,iteratorKey,.object valuesId⟩
def following (x y : Literal) : Lookup := ⟨(iterator x y).1,nextKey,.object nextId⟩
def start (x y : Literal) := Indexed.start (iterator x y).2 array.1 .value

structure Installed (x y : Literal) : Prop where
  newArray : initial.node array.1 = none
  firstReceiver : (left x).1 = context x a ∧ array.2.node a = none
  secondReceiver : (right x y).1 = context y b ∧ (first x).node b = none
  distinct : a ≠ b
  literal : Arrays.literal (some 1) (items.map some) = some (buffer items)
  saved : (source x y).node array.1 = some (buffer items) ∧
    (source x y).node a = some StringFlags.literal ∧ (source x y).node b = some StringFlags.literal
  getIterator : method.Read (source x y)
  fresh : (source x y).node (iterator x y).1 = none
  getNext : (following x y).Read (iterator x y).2

theorem installed (x y : Literal) : Installed x y :=
  ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,Nat.ne_of_lt (Nat.lt_succ_self _),rfl,⟨rfl,rfl,rfl⟩,
    get_iff.mpr rfl,rfl,get_iff.mpr rfl⟩

end JsProof.Test262.RegExpDot
