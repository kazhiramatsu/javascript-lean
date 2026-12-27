import Test262IteratorObjects
import Test262StringMatchIteratorRealm

/-! A fresh realm projection shared by RegExp String iterator scripts.
The ordinary prototype objects, @@matchAll, species accessor, flags
getter, next, Function.prototype.call and Symbol keys are distinct.
Direct regular expression literals supply the source, never a printed
representation chosen by EscapeRegExpPattern. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.RegExpIterator
open Objects
open Values (Text)
open PrimitiveHome (key)
open StringScripts (World proto)
open StringMatchIterator (pristine native ctor species)
open IteratorObjects (Kind)

inductive Pattern where
  | dot | word
  deriving Repr, DecidableEq, Lean.ToExpr

def Pattern.source : Pattern → Text
  | .dot => [46]
  | .word => [92,119]

def flags (global : Bool) : Text := if global then [103] else []

def functionPrototype : ObjectId := 39
def base : ObjectId := 40
def prototype : ObjectId := 41
def nextId : ObjectId := 42
def symbolId : ObjectId := 43
def globalId : ObjectId := 44
def callId : ObjectId := 45

def initial : StringFlags.Realm :=
  let f := proto 0 [(key "call",BoxedBrand.link callId)]
  let symbols := proto functionPrototype
    [(key "matchAll",.data (.symbol Symbols.Constant.matchAll.id) false false false),
     (key "iterator",.data (.symbol Symbols.Constant.iterator.id) false false false),
     (key "toStringTag",.data (.symbol Symbols.Constant.toStringTag.id) false false false)]
  let root := proto 0 [(key "Symbol",BoxedBrand.link symbolId),(key "RegExp",BoxedBrand.link ctor)]
  let h := pristine.heap
  ⟨{h with nodes := h.nodes ++
    [f,proto 0,Kind.regexp.prototype base nextId,IteratorObjects.method functionPrototype,
     symbols,root,proto functionPrototype]},{}⟩

def original (g : Bool) := StringFlags.create initial (flags g)
def matcher (g : Bool) := StringFlags.create (original g).2 (flags g)

def Allocated (r : StringFlags.Realm) (g : Bool) (result : ObjectId × StringFlags.Realm) :=
  result = StringFlags.create r (flags g) ∧ r.heap.node result.1 = none ∧
    result.2.heap.node result.1 = some StringFlags.literal ∧
    StringFlags.original result.2.scope result.1 = some (flags g)

theorem allocated (r : StringFlags.Realm) (g : Bool) :
    Allocated r g (StringFlags.create r (flags g)) :=
  let fresh := StringFlags.fresh r (flags g)
  ⟨rfl,fresh.1,fresh.2.1,fresh.2.2.1⟩

structure Selected (g : Bool) (i : ObjectId) (r : StringFlags.Realm) : Prop where
  globalKey : Get (native r.scope) r.heap globalId (key "Symbol") (.object globalId) 3
    (.normal (.object symbolId),r.heap)
  keyValue : Get (native r.scope) r.heap symbolId (key "matchAll") (.object symbolId) 3
    (.normal (.symbol Symbols.Constant.matchAll.id),r.heap)
  method : Get (native r.scope) r.heap i StringFlags.matchingKey (.object i) 3
    (.normal (.object StringFlags.matchAll),r.heap)
  constructor : Get (native r.scope) r.heap i (key "constructor") (.object i) 3
    (.normal (.object ctor),r.heap)
  speciesRead : Get (native r.scope) r.heap ctor species (.object ctor) 3
    (.normal (.object ctor),r.heap)
  flagsRead : RegExpFlags.Accessed (StringFlags.getter r.scope) StringFlags.accessor 3
    r.heap i Strings.Protocol.flags (.normal (.primitive (.text (flags g))),r.heap)
  regexp : StringFlags.isRegExp r.scope r.heap (.object i) = some (.normal true,r.heap)
  branded : StringFlags.original r.scope i = some (flags g)
  proto : Get (native r.scope) r.heap ctor (key "prototype") (.object ctor) 3
    (.normal (.object StringFlags.prototype),r.heap)

theorem selected (g : Bool) : Selected g (original g).1 (original g).2 := by
  cases g <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,RegExpFlags.access_iff.mp rfl,rfl,rfl,get_iff.mpr rfl⟩

end JsProof.Test262.RegExpIterator
