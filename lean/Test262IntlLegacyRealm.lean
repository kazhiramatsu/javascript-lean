import ObjectIntlLegacy
import Test262IntlConstructionFacts
import Test262SymbolIdentity
import Test262Reflexivity

/-!
Extend the shared service realm with inherited format, resolvedOptions,
Function.prototype[@@hasInstance] and Symbol.hasInstance. Both the API
constructor and the getter projection agree with the metadata tables.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacy
open Values Objects


open Intl.Legacy (Family)
open IntlConstruction (root ctor proto initial functionProto symbolCtor toStringId callId
  global constructor classPrototype access bound selected Proper proper)
open GeneratorMeta (fn key Store)
open ConstructorRealm (instanceObject)

def hasKey := Key.symbol Symbols.Constant.hasInstance.id
def poisonId := 11
def errorProto := 12
def formatId := 13
def resolvedId := 14
def instanceId := 15
def receiverId := 16
def createdId := 17
def functionParent :=
  (IntlConstruction.plain.put (key "call") (.data (.object callId) true false true)).put
    hasKey (.data (.object instanceId) false false false)
def symbolConstructor := fn functionProto "Symbol" 0 [(key "toStringTag",.data (.symbol 0) false false false),
  (key "hasInstance",.data (.symbol Symbols.Constant.hasInstance.id) false false false)]
def parent (f : Family) :=
  ((classPrototype f.service).put (key "format") (.accessor (some formatId) none false true)).put
    (key "resolvedOptions") (.data (.object resolvedId) true false true)
def setup (f : Family) :=
  let h := (((initial f.service).setNode proto (parent f)).setNode functionProto functionParent).setNode
    symbolCtor symbolConstructor
  let h := (h.allocate (fn functionProto "get" 0)).2
  let h := (h.allocate IntlConstruction.plain).2
  let h := (h.allocate (fn functionProto "get format" 0)).2
  let h := (h.allocate (fn functionProto "resolvedOptions" 0)).2
  (h.allocate (fn functionProto "[Symbol.hasInstance]" 1)).2

def make (h : Store) := (h.allocate (instanceObject proto)).2
def withReceiver (f : Family) := make (setup f)
def withBoth (f : Family) := make (withReceiver f)

def poison : Calls Unit := fun id self args h =>
  if id = poisonId ∧ self = .object ctor ∧ args = [] then
    (.throwValue (.object h.nodes.length),(h.allocate (instanceObject errorProto)).2)
  else (.typeError,h)

def membership (call : Calls Unit) : HasInstance.Ops Unit where
  callable _ i := decide (i = ctor)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get call h i ConstructorRealm.protoKey (.object i) h.nodes.length
  walk := HasInstance.ordinaryWalk

def ownOps (legacy : SymbolId) : Intl.Legacy.Ops Unit where
  ctor := ctor
  ordinary := membership poison
  legacy := legacy
  lookup h i k := Objects.get poison h i k (.object i) h.nodes.length

structure Ready (f : Family) : Prop where
  named : IntlConstruction.Selected f.service (setup f)
  symbol : access (setup f) global (key "Symbol") (.object symbolCtor)
  keySlot : access (setup f) symbolCtor (key "hasInstance") (.symbol Symbols.Constant.hasInstance.id)
  inherited : access (setup f) ctor hasKey (.object instanceId)
  formatSlot : "format" ∈ IntlAPI.getters f.name
  resolved : (⟨["Intl",f.name,"prototype"],"resolvedOptions","resolvedOptions",0⟩ : Properties.Method)
    ∈ IntlAPI.methods f.name
  plain : (setup f).node receiverId = none
  first : Proper f.service .omitted (setup f) receiverId (withReceiver f)
  parent : (withReceiver f).node receiverId = some (instanceObject proto)
  second : Proper f.service .omitted (withReceiver f) createdId (withBoth f)
  invoke : access (withReceiver f) ctor (key "call") (.object callId)

theorem ready (f : Family) : Ready f := by
  have selected0 := selected (s:=f.service) (h:=setup f) (by cases f <;> kernel_rfl)
  have selected1 := selected (s:=f.service) (h:=withReceiver f) (by cases f <;> kernel_rfl)
  exact ⟨selected0,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    by cases f <;> exact .head _,by cases f <;> exact .tail _ (.head _),rfl,
    proper selected0 (by cases f <;> kernel_rfl),rfl,proper selected1 (by cases f <;> kernel_rfl),
    get_iff.mpr (by cases f <;> rfl)⟩

end JsProof.Test262.IntlLegacy
