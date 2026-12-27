import Test262IteratorStart

/-! ECMA-262 (2025) §§23.1.3.38, 23.1.3.40 and 23.1.5.1–2. Install
the remaining projected Array intrinsics with the same %Iterator.prototype%
as the String or RegExp String iterator. Their identities are disjoint.
No array element is requested by a mere prototype query. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArrayIterator
open Objects
open IteratorObjects (Source tagKey iteratorKey nextKey)
open PrimitiveHome (key)
open StringScripts (World proto getter)
open BoxedBrand (link)

inductive Context where
  | bare
  | following (x : Source)
  deriving Lean.ToExpr

def Context.kind : Context → IteratorObjects.Kind
  | .bare => .string
  | .following x => x.kind

def Context.prior : Context → World
  | .bare => StringIteration.initial
  | .following x => x.heap

def tag := Assignments.ascii "Array Iterator"
def Context.owner (c : Context) := c.prior.nodes.length
def Context.valuesId (c : Context) := c.owner + 1
def Context.nextId (c : Context) := c.owner + 2

def Context.holder (c : Context) :=
  proto c.kind.base [(nextKey,link c.nextId),
    (tagKey,.data (.primitive (.text tag)) false false true)]

def Context.arrayPrototype (c : Context) :=
  proto 0 [(Assign.lengthKey,Arrays.lengthDesc 0 true),(Conversion.toStringKey,link 4),(key "values",link c.valuesId),
    (iteratorKey,link c.valuesId)]

def Context.world (c : Context) : World :=
  let t := (c.prior.setNode 1 c.arrayPrototype).setNode 3 (proto c.kind.functionPrototype)
  {t with nodes := t.nodes ++
    [c.holder,proto c.kind.functionPrototype,IteratorObjects.method c.kind.functionPrototype]}

def empty := Arrays.build (some 1) 0 []
def Context.array (c : Context) := c.world.allocate empty
def Context.iterator (c : Context) := c.array.2.allocate (proto c.owner)
def Context.heap (c : Context) := c.iterator.2

structure Created (c : Context) : Prop where
  source : Arrays.literal (some 1) [] = some empty
  fresh : c.world.node c.array.1 = none
  stored : c.array.2.node c.array.1 = some empty
  symbol : Get getter c.array.2 c.kind.globalId (key "Symbol") (.object c.kind.globalId) 3
    (.normal (.object c.kind.symbolId),c.array.2)
  keyValue : Get getter c.array.2 c.kind.symbolId (key "iterator") (.object c.kind.symbolId) 3
    (.normal (.symbol Symbols.Constant.iterator.id),c.array.2)
  values : c.arrayPrototype.own (key "values") = some (link c.valuesId)
  method : Get getter c.array.2 c.array.1 iteratorKey (.object c.array.1) 2
    (.normal (.object c.valuesId),c.array.2)
  coerced : Lineage.coerce StringCreation.boxes c.array.2 (.object c.array.1) =
    some (.normal c.array.1,c.array.2)
  newIdentity : c.array.2.node c.iterator.1 = none
  generator : c.heap.node c.iterator.1 = some (proto c.owner)
  holder : c.heap.node c.owner = some c.holder

end JsProof.Test262.ArrayIterator
