import ObjectStringProtocolPair
import Test262RegExpBirthFlags
import Test262RegExpUnicodeMatch

/-! Add String, its static fromCharCode and prototype match and
search to the ordinary RegExp realm. Match and search symbol
properties on RegExp.prototype have distinct function identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open Values (Text)
open RegExpMatch (Lookup Resolved resolved)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype globalId)
open StringScripts (proto World getter)
open Objects.Strings.Protocol.Pair (Method)

def ctor := RegExpCursor.initial.nodes.length
def staticId := ctor+1
def matchFn := ctor+2
def searchFn := ctor+3
def queryFn := ctor+4

def name : Method → String
  | .matching => "match"
  | .search => "search"

def methodId : Method → ObjectId
  | .matching => matchFn
  | .search => searchFn

def hookId : Method → ObjectId
  | .matching => StringFlags.matcher
  | .search => queryFn

def symbol : Method → Key
  | .matching => .symbol Symbols.Constant.matching.id
  | .search => .symbol Symbols.Constant.search.id

def initial : World :=
  let h := RegExpCursor.initial
  let root := ((h.node globalId).getD {}).put (key "String") (BoxedBrand.link ctor)
  let str := ((h.node 13).getD {}).put (key "match") (BoxedBrand.link matchFn)
  let rx := ((h.node StringFlags.prototype).getD {}).put (symbol .search) (BoxedBrand.link queryFn)
  let t := ((h.setNode globalId root).setNode 13
    (str.put (key "search") (BoxedBrand.link searchFn))).setNode StringFlags.prototype rx
  let f := proto functionPrototype
  let c := proto functionPrototype [(key "prototype",.data (.object 13) false false false),
    (key "fromCharCode",BoxedBrand.link staticId)]
  {(t.setNode StringFlags.matcher f) with nodes :=
    (t.setNode StringFlags.matcher f).nodes ++ [c,f,f,f,f]}

def path : List Lookup :=
  [⟨globalId,key "String",.object ctor⟩,⟨ctor,key "fromCharCode",.object staticId⟩]

def method (h : World) (m : Method) (s : Text) :=
  Objects.get getter h 13 (key (name m)) (.primitive (.text s)) 3

def Found (h : World) (m : Method) (s : Text) :=
  StringScripts.wrapperPrototype (.primitive (.text s)) = some 13 ∧
  Get getter h 13 (key (name m)) (.primitive (.text s)) 3 (.normal (.object (methodId m)),h)

theorem ready (m : Method) (s : Text) : Resolved initial path ∧ Found initial m s ∧
    (Lookup.mk StringFlags.prototype (symbol m) (.object (hookId m))).Read initial := by
  cases m <;> exact ⟨resolved rfl,⟨rfl,get_iff.mpr rfl⟩,Lookup.read rfl⟩

end JsProof.Test262.RegExpText
