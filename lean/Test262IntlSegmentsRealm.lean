import Test262Reflexivity
import ObjectIntlSegments
import Test262IntlConstructionFacts
import Test262SymbolIdentity

/-!
A fresh intrinsic slice for the Segmenter and Segments prototype
methods. The Segments object's private record retains the original
UTF-16 string. No segmentation data is needed to locate the methods.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (ctor proto functionProto symbolCtor plain callId calls access)
open GeneratorMeta (fn)
open Intl.Segments (Source brand stored segment created)

def segmentId := 11
def containingId := 12
def iteratorId := 13
def segmentsProto := 14
def segmenterId := 15
def segmentsId := 16
def symbol := Symbols.Constant.iterator.id
def iteratorKey := Key.symbol symbol

def segmenterBase :=
  (IntlConstruction.classPrototype .segmenter).put (key "segment")
    (.data (.object segmentId) true false true)
def symbolCtorObject :=
  fn functionProto "Symbol" 0 [(key "toStringTag",.data (.symbol 0) false false false),
    (key "iterator",.data (.symbol symbol) false false false)]
def base :=
  (plain.put (key "containing") (.data (.object containingId) true false true)).put
    iteratorKey (.data (.object iteratorId) true false true)
def member := fn functionProto "containing" 1
def iterator := fn functionProto "[Symbol.iterator]" 0

def initial :=
  let h := ((IntlConstruction.initial .segmenter).setNode proto segmenterBase).setNode symbolCtor
    symbolCtorObject
  let h := (h.allocate (fn functionProto "segment" 1)).2
  let h := (h.allocate member).2
  let h := (h.allocate iterator).2
  (h.allocate base).2

def started := (initial.allocate (ConstructorRealm.instanceObject proto)).2
def ready := (started.allocate (ConstructorRealm.instanceObject segmentsProto)).2

def slots := Intl.register (fun _ _ => false) segmenterId .segmenter
def input (text : Text) : Source := ⟨segmenterId,text⟩
def storage (text : Text) := stored segmentsId (input text)
def current : V := .object segmentsId
def toText : Intl.Segments.ToText Unit
  | h,.primitive (.text s) => some (.normal s,h)
  | _,_ => none

def callable : IntrinsicType.Callability :=
  fun i => IntlConstruction.callable i || [segmentId,containingId,iteratorId].contains i

structure Created (text : Text) : Prop where
  listed : (⟨["Intl","Segmenter","prototype"],"segment","segment",1⟩ : Properties.Method)
    ∈ IntlAPI.methods "Segmenter"
  constructed : IntlConstruction.Proper .segmenter .omitted initial segmenterId started
  method : access started segmenterId (key "segment") (.object segmentId)
  initialized : slots segmenterId "Segmenter" = true
  obtained : segment segmentsProto slots (.object segmenterId) (.primitive (.text text)) started toText =
    some (.normal (current,storage text),ready)
  own : ready.node segmentsId = some (ConstructorRealm.instanceObject segmentsProto)
  data : brand (storage text) current = some (input text)
  callableMethod : IntrinsicType.typeOf callable (.object containingId) = str "function"
  selected : access ready segmentsId (key "containing") (.object containingId)
  invoked : access ready containingId (key "call") (.object callId)
  symbolSlot : access ready symbolCtor (key "iterator") (.symbol symbol)
  iterable : access ready segmentsId iteratorKey (.object iteratorId)
  label : access ready iteratorId (key "name") (str "[Symbol.iterator]")

theorem createdHere (text : Text) : Created text := by
  have selected := IntlConstruction.selected (s:=.segmenter) (h:=initial) (by kernel_rfl)
  have branded : slots segmenterId "Segmenter" = true := by kernel_rfl
  have make := created (s:=text) (u:=started) (h:=started) (input:=.primitive (.text text))
    (convert:=toText) segmentsProto branded rfl
  refine ⟨.tail _ (.tail _ (.head _)),IntlConstruction.proper selected ?_,get_iff.mpr ?_,
    branded,make.1,make.2.1,make.2.2,?_,get_iff.mpr ?_,get_iff.mpr ?_,get_iff.mpr ?_,
    get_iff.mpr ?_,get_iff.mpr ?_⟩
  all_goals kernel_rfl

end JsProof.Test262.IntlSegments
