import ObjectRegExpDisplay
import Test262RegExpCopy
import Test262RegexpFlagAccess

/-! The source getter is a real accessor in the realm projection.
Object.getOwnPropertyDescriptor creates a new ordinary descriptor
record. Reading the record's get field returns the same function and
its inherited call method. No invocation occurs during extraction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpSource
open Objects
open RegExpDisplay (descriptor)
open RegExpConstructor (sourceKey)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype callId)
open RegExpMatch (Lookup Resolved resolved)
open StringScripts (World State proto)
open StringFlags (prototype)
open StringMatchIterator (ctor)

def fn := RegExpModifier.initial.heap.nodes.length
def objectCtor := fn+1
def getOwn := fn+2
def typeError := fn+3
def functionCtor := fn+4

def method := proto functionPrototype
  [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false true),
   (key "name",.data (.primitive (.text (Assignments.ascii "get source"))) false false true)]

def initial : StringFlags.Realm :=
  let h := RegExpModifier.initial.heap
  let origin := (h.node prototype).getD {}
  let global := (h.node globalId).getD {}
  let intrinsic := (h.node ctor).getD {}
  let root := ((global.put (key "Object") (BoxedBrand.link objectCtor)).put
    (key "TypeError") (BoxedBrand.link typeError)).put (key "Function") (BoxedBrand.link functionCtor)
  let k := ((h.setNode prototype (origin.put sourceKey (descriptor fn))).setNode globalId
    root).setNode ctor {intrinsic with prototype := some functionPrototype}
  let holder := proto functionPrototype [(key "getOwnPropertyDescriptor",BoxedBrand.link getOwn)]
  let fnCtor := proto functionPrototype
    [(key "prototype",.data (.object functionPrototype) false false false)]
  ⟨{k with nodes := k.nodes ++ [method,holder,proto functionPrototype,proto functionPrototype,fnCtor]},{}⟩

def lookup : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,
   ⟨objectCtor,key "getOwnPropertyDescriptor",.object getOwn⟩,
   RegExpModifier.ctorName,RegExpModifier.proto]

def result := initial.heap.allocate (IntrinsicOwn.materialize 0 (descriptor fn))

def invoked : List Lookup :=
  [⟨fn,key "call",.object callId⟩,⟨globalId,key "TypeError",.object typeError⟩,
   ⟨globalId,key "Symbol",.object RegExpIterator.symbolId⟩]

structure Extracted : Prop where
  path : Resolved initial.heap lookup
  query : IntrinsicOwn.getOwnDescriptor initial.heap prototype 0 sourceKey =
    some (.normal (.object result.1),result.2)
  fresh : IntrinsicOwn.Fresh initial.heap result.2 0 result.1 (descriptor fn)
  read : IntrinsicOwn.Reads result.2 result.1 IntrinsicOwn.Part.getter.key (.object fn)
  function : result.2.node fn = some method
  call : Resolved result.2 invoked

theorem extracted : Extracted := by
  have f := IntrinsicOwn.created initial.heap 0 (descriptor fn)
  exact ⟨resolved rfl,rfl,f,f.read (f := .getter) rfl,f.preserves rfl,resolved rfl⟩

def native (h : World) (i : ObjectId) :=
  decide (search h i sourceKey 3 = some (some ⟨prototype,descriptor fn⟩))

theorem available (ok : native h i = true) :
    Search h i sourceKey 3 (some ⟨prototype,descriptor fn⟩) :=
  search_iff.mpr (of_decide_eq_true ok)

theorem prototype_get (render : RegExpDisplay.Render) :
    Get (RegExpDisplay.calls prototype fn (fun _ => none) render StringScripts.getter)
      initial.heap prototype sourceKey (.object prototype) 3
      (.normal (.primitive (.text RegExpDisplay.empty)),initial.heap) :=
  RegExpDisplay.prototype_read rfl (available rfl) _ _

end JsProof.Test262.RegExpSource
