import Test262StringMatchFallback

/-! Pristine RegExp constructor projection. The constructor's inherited
selection, its species getter and the original's inherited accessors
use the ordinary object operations. The native constructor, prototype,
species getter and exec occupy different nodes from the two expressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMatchIterator
open Objects
open Values (Text)
open StringFlags (prototype create matchAll)
open StringMatchCreation (flags Created)
open PrimitiveHome (key)
open Strings.MatchCreation (Input)

def ctor : ObjectId := 36
def speciesGetter : ObjectId := 37
def builtinExec : ObjectId := 38
def species := Key.symbol Symbols.Constant.species.id

def pristine : StringFlags.Realm :=
  let o := StringFlags.origin.put (key "constructor") (BoxedBrand.link ctor)
  let h := StringFlags.initial.heap.setNode prototype
    (o.put (key "exec") (BoxedBrand.link builtinExec))
  let c := StringScripts.proto 0
    [(key "prototype",.data (.object prototype) false false false),
     (species,.accessor (some speciesGetter) none false true)]
  ⟨{h with nodes := h.nodes ++ [c,{},{}]},{}⟩

def native (scope : StringFlags.Scope) : Calls StringScripts.State := fun f v args h =>
  if f = speciesGetter then (.normal v,h) else StringFlags.getter scope f v args h

def first := create pristine flags

def original (s : Text) (arg : Input) : Created := ⟨first.1,s,arg.source,first.2⟩

theorem launched {s : Text} (ok : Strings.allowed s = true) (arg : Input) :
    StringMatchCreation.Launched pristine (.primitive (.text s)) arg (original s arg) := by
  exact ⟨StringEdition.listed _,
    Strings.MatchCreation.fallback (v := .primitive (.text s)) rfl _ _ _,
    Strings.allowed_iff.mp ok,pristine.heap,
    Strings.coerce_iff.mp (Strings.MatchCreation.primitive ok ..),
    StringMatchCreation.allocated pristine s arg⟩

theorem lookup (s : Text) (arg : Input) :
    StringMatchCreation.method (original s arg) =
      some (.normal (.object matchAll),first.2.heap) := rfl

structure Selected : Prop where
  constructor : Get (native first.2.scope) first.2.heap first.1 (key "constructor")
    (.object first.1) 3 (.normal (.object ctor),first.2.heap)
  getter : Get (native first.2.scope) first.2.heap ctor species (.object ctor) 3
    (.normal (.object ctor),first.2.heap)
  inherited : RegExpFlags.Accessed (StringFlags.getter first.2.scope)
    StringFlags.accessor 3 first.2.heap first.1 Strings.Protocol.flags
    (.normal (.primitive (.text flags)),first.2.heap)
  regexp : StringFlags.isRegExp first.2.scope first.2.heap (.object first.1) =
    some (.normal true,first.2.heap)
  brand : StringFlags.original first.2.scope first.1 = some flags
  proto : Get (native first.2.scope) first.2.heap ctor (key "prototype")
    (.object ctor) 3 (.normal (.object prototype),first.2.heap)

theorem selected : Selected :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,RegExpFlags.access_iff.mp rfl,rfl,rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StringMatchIterator
