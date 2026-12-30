import ObjectReflectConstruct
import ObjectIntlPrototype
import Test262IntlConstructionFacts
import Test262DynamicMetadataRealm
import ObjectProxyQueries
import ObjectDenseApply
import Test262Reflexivity

/-!
An empty Function body is the only dynamic source admitted. Use the
ordinary dynamic-function construction theorem. Rebase its addresses
into the Intl world and keep the constructor tag on the derived proxy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPoisonTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (functionProto symbolCtor functionCtor calls access ctor proto plain global)
open GeneratorMeta (fn hidden)
open ConstructorRealm (protoKey)
open ArrayCallback.Dense (buffer)

inductive Kind where
  | display | segmenter
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.service : Kind → Intl.Service
  | .display => .display
  | .segmenter => .segmenter

def dynamicId := 11
def valueProto := 12
def getId := 13
def handler := 14
def proxy := 15
def errorProto := 16
def reflect := 17
def reflectCall := 18
def proxyCtor := 19
def arrayProto := 20
def errors := 21
def args := 22
def raised := 23

def dynamicFunction := fn functionProto "anonymous" 0 [GeneratorMeta.link valueProto true]
def valueParent := plain.put (key "constructor") (.data (.object dynamicId) true false true)
def holder := plain.put (key "get") (.fresh (.object getId))
def reflectObject := plain.put (key "construct") (.data (.object reflectCall) true false true)
def errorParent := plain.put (key "constructor") (.data (.object errors) true false true)
def globals : Object := { plain with properties:=[hidden "Intl" (.object IntlConstruction.root) true,
  hidden "Function" (.object functionCtor) true,hidden "Proxy" (.object proxyCtor) true,
  hidden "Reflect" (.object reflect) true,hidden "Test262Error" (.object errors) true] }

def initial (k : Kind) : Store :=
  let h := (IntlConstruction.initial k.service).setNode global globals
  let h := (h.allocate dynamicFunction).2
  let h := (h.allocate valueParent).2
  let h := (h.allocate (fn functionProto "get" 2)).2
  let h := (h.allocate holder).2
  let h := (h.allocate plain).2
  let h := (h.allocate errorParent).2
  let h := (h.allocate reflectObject).2
  let h := (h.allocate (fn functionProto "construct" 2)).2
  let h := (h.allocate (fn functionProto "Proxy" 2)).2
  let h := (h.allocate (buffer (some 0) [])).2
  let h := (h.allocate (fn functionProto "Test262Error" 1 [GeneratorMeta.link errorProto true])).2
  (h.allocate (buffer (some arrayProto) [])).2

def links : Proxies.Forward.Links Unit := fun _ i =>
  if i = proxy then .live dynamicId handler else .ordinary

def enabled : Reflection.Construct.Enabled Unit := fun h i =>
  match links h i with
  | .live target _ => decide (target = dynamicId)
  | .ordinary => decide (i = ctor ∨ i = dynamicId)
  | .revoked => false

structure Ready (k : Kind) : Prop where
  allowed : k.service.requiresNew = true
  picked : IntlConstruction.Selected k.service (initial k)
  compiler : access (initial k) global (key "Function") (.object functionCtor)
  function : DynamicMetadata.Made .construct
  name : (DynamicFunction.dynamicNode DynamicMetadata.code).own (key "name") =
    dynamicFunction.own (key "name")
  arity : (DynamicFunction.dynamicNode DynamicMetadata.code).own (key "length") =
    dynamicFunction.own (key "length")
  oldParent : (DynamicFunction.dynamicNode DynamicMetadata.code).own protoKey =
    some (.data (.object DynamicFunction.prototypeId) true false false)
  newParent : dynamicFunction.own protoKey = some (.data (.object valueProto) true false false)
  create : access (initial k) global (key "Proxy") (.object proxyCtor)
  proxyTarget : links (initial k) proxy = .live dynamicId handler
  argument : (initial k).node args = some (buffer (some arrayProto) [])
  reflectName : access (initial k) global (key "Reflect") (.object reflect)
  method : access (initial k) reflect (key "construct") (.object reflectCall)
  testError : access (initial k) global (key "Test262Error") (.object errors)
  checked : Reflection.Construct.select enabled (initial k) (.object ctor) (some (.object proxy)) =
    some (ctor,proxy)

theorem ready (k : Kind) : Ready k := by
  refine ⟨?_,IntlConstruction.selected ?_,get_iff.mpr ?_,DynamicMetadata.made _,?_,?_,?_,?_,
    get_iff.mpr ?_,?_,?_,get_iff.mpr ?_,get_iff.mpr ?_,get_iff.mpr ?_,?_⟩
  all_goals cases k <;> kernel_rfl

end JsProof.Test262.IntlPoisonTarget
