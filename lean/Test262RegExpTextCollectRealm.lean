import Test262RegExpTextCall
import ObjectArrayFromWrites
import ObjectArrayCallback
import ObjectArrayConcat
import ObjectArraySpecies

/-! Extend the projection of the untouched realm after allocating the
script's function and prototype. This is an initial model of the Array
and Iterator intrinsics, not additional JavaScript statements. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect
open Objects
open StringScripts (World State)
open RegExpIterator (base globalId functionPrototype)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open GeneratorMeta (fn)
open BoxedBrand (link)

def arrayProto := RegExpSteps.ops.arrayPrototype
def arrayId := RegExpProtocol.initial.nodes.length + 2
def fromId := arrayId + 1
def mapId := arrayId + 2
def concatId := arrayId + 3
def speciesId := arrayId + 4
def identityId := arrayId + 5
def stringId := arrayId + 6
def stringSite : StringMethodLoan.Site := ⟨key "matchAll",stringId⟩

def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def speciesKey := Key.symbol Symbols.Constant.species.id
def spreadKey := Key.symbol Symbols.Constant.isConcatSpreadable.id

def arrayNode := fn functionPrototype "Array" 1
  [GeneratorMeta.link arrayProto false,(key "from",link fromId),
   (speciesKey,.accessor (some speciesId) none false true)]

def intrinsic : List Objects.Object :=
  [arrayNode,fn functionPrototype "from" 1,fn functionPrototype "map" 1,
    fn functionPrototype "concat" 1,fn functionPrototype "get [Symbol.species]" 0,
    fn functionPrototype "[Symbol.iterator]" 0,fn functionPrototype "matchAll" 1]

def stock (h : World) : Option World := do
  guard (h.nodes.length = arrayId)
  let proto ← h.node arrayProto
  let root ← h.node globalId
  let iter ← h.node base
  let string ← h.node 13
  let top := (root.put (key "Array") (link arrayId)).put (key "undefined")
    (.data .undef false false false)
  let array := ((proto.put (key "constructor") (link arrayId)).put
    (key "map") (link mapId)).put (key "concat") (link concatId)
  let t := {h with nodes := h.nodes ++ intrinsic}
  let u := t.setNode 13 (string.put stringSite.key (link stringId))
  return ((u.setNode globalId top).setNode arrayProto array).setNode base
    (iter.put iteratorKey (link identityId))

def fromSites : List Lookup :=
  [⟨globalId,key "Array",.object arrayId⟩,⟨arrayId,key "from",.object fromId⟩]

def mapSite (i : ObjectId) : Lookup := ⟨i,key "map",.object mapId⟩
def concatSite (i : ObjectId) : Lookup := ⟨i,key "concat",.object concatId⟩
def undefSite : Lookup := ⟨globalId,key "undefined",.undef⟩

def initial (f : RegExpBorrowedText.Header) :=
  (RegExpBorrowedText.install RegExpProtocol.initial f).bind stock

theorem initialized (ok : initial f = some h) :
    ∃ t, RegExpBorrowedText.Installed RegExpProtocol.initial f t ∧
      t.nodes.length = arrayId ∧ stock t = some h := by
  obtain ⟨t,start,ready⟩ := Assign.bind_some_iff.mp ok
  refine ⟨t,RegExpBorrowedText.installed start,?_,ready⟩
  obtain ⟨_,valid,_⟩ := Assign.bind_some_iff.mp ready
  unfold guard at valid
  split at valid
  next yes => exact yes
  next => cases valid

theorem distinct : iteratorKey ≠ speciesKey ∧ speciesKey ≠ spreadKey ∧
    iteratorKey ≠ spreadKey ∧ RegExpIterator.nextId ≠ identityId := by decide

end JsProof.Test262.RegExpTextCollect
