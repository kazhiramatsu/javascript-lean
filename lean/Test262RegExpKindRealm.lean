import Test262RegExpCoercion
import Test262PrimitiveDispatch

/-! Intrinsic layout for RegExp instance tests. Expose the real
Function.prototype chain and the inherited @@hasInstance method.
Errors are allocated with the current realm's TypeError prototype.
Capabilities are projected only for the specified constructor and
method identities. Fresh plain objects have neither internal method. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind
open Objects
open PrimitiveHome (key)
open RegExpMatch (Lookup)
open RegExpIterator (globalId functionPrototype)
open RegExpSource (objectCtor functionCtor typeError)
open RegExpCoercion (errorCtor errorPrototype)
open StringScripts (World State proto)
open StringMatchIterator (ctor)
open IntrinsicVerify (Capabilities)

def base := RegExpCoercion.initial RegExpCoercion.Parser.noneGiven
def typePrototype := base.nodes.length
def hasFn := typePrototype+1
def isProtoFn := typePrototype+2
def hasKey := Key.symbol Symbols.Constant.hasInstance.id

def initial : StringFlags.Realm :=
  let obj := ((base.node 0).getD {}).put (key "isPrototypeOf") (BoxedBrand.link isProtoFn)
  let oc := RegExpInvalid.constructor functionPrototype 0
  let fc := ((base.node functionPrototype).getD {}).put hasKey (.data (.object hasFn) false false false)
  let fp := fc.put (key "constructor") (BoxedBrand.link functionCtor)
  let te := RegExpInvalid.constructor errorCtor typePrototype
  let h := (((base.setNode 0 (obj.put (key "constructor") (BoxedBrand.link objectCtor))).setNode
    objectCtor oc).setNode functionPrototype fp).setNode typeError te
  let extra := [RegExpInvalid.origin errorPrototype typeError,proto functionPrototype,
    proto functionPrototype]
  ⟨{h with nodes := h.nodes ++ extra},{}⟩

inductive Family where
  | regexp | typeError | object | function
  deriving Lean.ToExpr, Repr, DecidableEq

def Family.name : Family → String
  | .regexp => "RegExp" | .typeError => "TypeError" | .object => "Object" | .function => "Function"

def Family.id : Family → ObjectId
  | .regexp => ctor | .typeError => RegExpSource.typeError | .object => objectCtor | .function => functionCtor

def Family.origin : Family → ObjectId
  | .regexp => StringFlags.prototype | .typeError => typePrototype | .object => 0
  | .function => functionPrototype

def Family.global (x : Family) : Lookup := ⟨globalId,key x.name,.object x.id⟩
def Family.prototype (x : Family) : Lookup := ⟨x.id,key "prototype",.object x.origin⟩
def Family.hook (x : Family) : Lookup := ⟨x.id,hasKey,.object hasFn⟩
def Family.method (x : Family) : Lookup := ⟨x.origin,key "isPrototypeOf",.object isProtoFn⟩

def isCtor (i : ObjectId) := [ctor,typeError,objectCtor,functionCtor,errorCtor].contains i

def intrinsic : Capabilities where
  callable i := isCtor i || [hasFn,isProtoFn,functionPrototype].contains i
  constructor := isCtor
  lawful i ok := by rw [ok];rfl

def boxing : Boxing.Realm State := ⟨0,StringScripts.wrapperPrototype,fun s _ _ => s⟩

theorem installed (x : Family) :
    x.global.Read initial.heap ∧ x.prototype.Read initial.heap ∧
    x.hook.Read initial.heap ∧ x.method.Read initial.heap ∧
    intrinsic.callable x.id = true ∧ intrinsic.constructor x.id = true := by
  cases x <;> exact ⟨Lookup.read rfl,Lookup.read rfl,Lookup.read rfl,Lookup.read rfl,rfl,rfl⟩

theorem methods : intrinsic.callable hasFn = true ∧ intrinsic.callable isProtoFn = true ∧
    intrinsic.constructor hasFn = false ∧ intrinsic.constructor isProtoFn = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.RegExpKind
