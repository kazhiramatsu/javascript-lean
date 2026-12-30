import Test262RegExpExecMatrix
import ObjectRegExpQuery

/-! A subclass prototype inherits the symbol methods but supplies its
own exec and its own global, sticky and other getters. The original
flags getter is overridden only in the match/replace variant. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)

def searchFn := RegExpStrictReset.initial.nodes.length
def createFn := searchFn + 1
def classId := searchFn + 2
def classProto := searchFn + 3
def execFn := searchFn + 4
def flagsFn := searchFn + 5
def globalFn := searchFn + 6
def stickyFn := searchFn + 7
def reflectId := searchFn + 12
def applyId := searchFn + 13
def holderKey := key "regExp"
def searchKey := Key.symbol Symbols.Constant.search.id

def accessor (id : ObjectId) := Descriptor.accessor (some id) none false true

def classObject := proto ctor [(key "prototype",.data (.object classProto) false false false)]
def prototype (flags : Bool) := proto StringFlags.prototype
  ([(key "constructor",link classId),(execKey,link execFn),
    (key "source",accessor (searchFn+8))] ++
    (if flags then [(Strings.Protocol.flags,accessor flagsFn)] else []) ++
   [(key "global",accessor globalFn),(key "ignoreCase",accessor (searchFn+9)),
    (key "multiline",accessor (searchFn+10)),(key "sticky",accessor stickyFn),
    (key "unicode",accessor (searchFn+11))])

def initial (flags : Bool) : World :=
  let h := RegExpStrictReset.initial
  let update (i : Nat) (k : Key) (v : Descriptor) := ((h.node i).getD {}).put k v
  let rx := update StringFlags.prototype searchKey (link searchFn)
  let symbols := (update symbolId (key "search")
    (.data (.symbol Symbols.Constant.search.id) false false false)).put
    (key "replace") (.data (.symbol Symbols.Constant.replace.id) false false false)
  let root := update globalId (key "Reflect") (link reflectId)
  let obj := update RegExpStrictReset.objectId (key "create") (link createFn)
  let t := (((h.setNode StringFlags.prototype rx).setNode symbolId symbols).setNode globalId root).setNode
    RegExpStrictReset.objectId obj
  let fn := proto functionPrototype
  let reflect := proto 0 [(key "apply",link applyId)]
  {t with nodes := t.nodes ++ [fn,fn,classObject,prototype flags,fn,fn,fn,fn,fn,fn,fn,fn,reflect,fn]}

def basePaths : List Lookup :=
  [⟨globalId,key "RegExp",.object ctor⟩,⟨ctor,key "prototype",.object StringFlags.prototype⟩]

def createPaths : List Lookup :=
  [⟨globalId,key "Object",.object RegExpStrictReset.objectId⟩,
   ⟨RegExpStrictReset.objectId,key "create",.object createFn⟩,
   ⟨classId,key "prototype",.object classProto⟩]

def searchPaths (i : ObjectId) :=
  RegExpMatch.symbol "search" Symbols.Constant.search.id ++ [⟨i,searchKey,.object searchFn⟩]

theorem inheritance (flags : Bool) :
    Resolved (initial flags) basePaths ∧ Resolved (initial flags) createPaths ∧
    (initial flags).node classId = some classObject ∧
    (initial flags).node classProto = some (prototype flags) ∧
    classObject.prototype = some ctor ∧
    (prototype flags).prototype = some StringFlags.prototype ∧
    Resolved (initial flags) (searchPaths classProto) := by
  cases flags <;> exact ⟨resolved rfl,resolved rfl,rfl,rfl,rfl,rfl,resolved rfl⟩

end JsProof.Test262.RegExpDuck
