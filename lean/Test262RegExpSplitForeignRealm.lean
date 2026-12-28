import ObjectConstructorRealm
import Test262RegExpSplitCapture
import ObjectLineage

/-! Two fresh ordinary global objects. A single host call returns a
record exposing the second global. Its intrinsic object, function,
array and regexp prototypes have separate identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitForeign
open Objects
open StringScripts (State World proto)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup Resolved resolved)
open PrimitiveHome (key)
open BoxedBrand (link)

def root := RegExpSplitRealm.initial.nodes.length
def host := root + 1
def factory := root + 2
def portal := root + 3
def bObject := root + 4
def bFunction := root + 5
def bArray := root + 6
def bRegExp := root + 7
def bExec := root + 8
def bObjectCtor := root + 9
def bFunctionCtor := root + 10
def bGlobal := root + 11

def realm : ConstructorRealm.Realm := ⟨bObject,bFunction⟩

def initial : World :=
  let h := RegExpSplitRealm.initial
  let global := ((h.node globalId).getD {}).put (key "$262") (.data (.object host) false false false)
  let obj := ((h.node RegExpItems.objId).getD {}).put (key "getPrototypeOf") (link root)
  let t := (h.setNode globalId global).setNode RegExpItems.objId obj
  let readOnly := fun i => Descriptor.data (.object i) false true false
  let intrinsic := fun i => Descriptor.data (.object i) false false false
  {t with nodes := t.nodes ++ [
    proto functionPrototype,proto 0 [(key "createRealm",readOnly factory)],
    proto functionPrototype,proto 0 [(key "global",readOnly bGlobal)],
    {properties := [(SpeciesConstructor.ctorKey,link bObjectCtor)]},
    proto bObject [(SpeciesConstructor.ctorKey,link bFunctionCtor)],
    proto bObject,proto bObject [(RegExpExec.execKey,link bExec)],proto bFunction,
    proto bFunction [(ConstructorRealm.protoKey,intrinsic bObject)],
    proto bFunction [(ConstructorRealm.protoKey,intrinsic bFunction)],
    proto bObject [(key "Object",link bObjectCtor),(key "Function",link bFunctionCtor)]]}

def hostPath : List Lookup :=
  [⟨globalId,key "$262",.object host⟩,⟨host,key "createRealm",.object factory⟩,
   ⟨portal,key "global",.object bGlobal⟩]

def functionPath : List Lookup := [⟨bGlobal,key "Function",.object bFunctionCtor⟩]

def methodPath : List Lookup :=
  [⟨globalId,key "Object",.object RegExpItems.objId⟩,
   ⟨RegExpItems.objId,key "getPrototypeOf",.object root⟩]

def objectPath (other : Bool) : List Lookup :=
  if other then
    [⟨bGlobal,key "Object",.object bObjectCtor⟩,⟨bObjectCtor,ConstructorRealm.protoKey,.object bObject⟩]
  else
    [⟨globalId,key "Object",.object RegExpItems.objId⟩,
     ⟨RegExpItems.objId,ConstructorRealm.protoKey,.object 0⟩]

theorem distinct : bGlobal ≠ globalId ∧ bObject ≠ 0 ∧ bFunction ≠ functionPrototype ∧
    bArray ≠ 1 ∧ bRegExp ≠ StringFlags.prototype ∧ bExec ≠ StringMatchIterator.builtinExec := by
  decide

theorem installed : Resolved initial hostPath ∧ Resolved initial functionPath ∧
    Resolved initial methodPath ∧ Resolved initial (objectPath true) ∧
    Resolved initial (objectPath false) ∧ initial.node bObject = some
      {properties := [(SpeciesConstructor.ctorKey,link bObjectCtor)]} :=
  ⟨resolved rfl,resolved rfl,resolved rfl,resolved rfl,resolved rfl,rfl⟩

def library (fn : ObjectId) : ConstructorRealm.Ops State :=
  ⟨StringScripts.getter,fun i => if i = fn then some realm else none,3⟩

theorem slot (fn : ObjectId) : (library fn).realm fn = some realm := ite_eq_left rfl

end JsProof.Test262.RegExpSplitForeign
