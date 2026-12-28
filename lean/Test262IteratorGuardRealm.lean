import Test262IteratorGuardRead

/-!
Finite realm for generator, next and valueOf methods, an inherited
getter on Number.prototype and the exact observable constructor
identities. Extra callback state survives all abrupt completions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

inductive Code where
  | callback (code : Callback)
  | valueOf (owner : ObjectId) (body : ConversionBody)
  | throwing
  | closeFlag (owner : ObjectId)
  | logGetter (owner : ObjectId) (label : Text)
  | immediate (owner : ObjectId)
  | gen (owner : ObjectId) (close : Bool)

structure Registers where
  errors : List (String × ObjectId) := []
  closures : List (ObjectId × Code) := []
  bodies : List (ObjectId × Option Datum) := []
  effects : Option (List Text) := none
  closed : Option Bool := none
  invalid : Bool := false

abbrev Memory := Heap Registers
abbrev Response := Outcome Registers V

def rootProto := IteratorPlan.initial.nodes.length
def numberProto := rootProto + 1

def newClass (h : Memory) (x : String) (parent : ObjectId) : Memory :=
  let fn := h.nodes.length
  let (_,t) := h.allocate (IteratorPlan.ctorObject (fn+1) none)
  let (_,t) := t.allocate {prototype := some parent,properties := [(key "constructor",hidden fn)]}
  {t with extra := {t.extra with errors := (x,fn)::t.extra.errors}}

def initial : Memory :=
  let h : Memory := ⟨IteratorPlan.initial.nodes,{errors := IteratorPlan.initial.extra.errors}⟩
  let (_,h) := h.allocate {}
  let (_,h) := h.allocate {prototype := some rootProto}
  newClass h "RangeError" 14

structure State where
  heap : Memory := initial
  objects : List (String × ObjectId) := []
  generators : List (String × Option Datum) := []

def allocateError (h : Memory) (x : String) : V × Memory := Id.run do
  if let some ctor := h.extra.errors.lookup x then
    if let some (.object proto) := staticRead h ctor (key "prototype") then
      let (id,h) := h.allocate {prototype := some proto}
      return (.object id,h)
  return (.undef,{h with extra := {h.extra with invalid := true}})

def raise (h : Memory) (x : String) : Response :=
  let (v,t) := allocateError h x
  (.throwValue v,t)

def stuck (h : Memory) : Response :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def install (h : Memory) (c : Code) : ObjectId × Memory :=
  let (id,t) := h.allocate {}
  (id,{t with extra := {t.extra with closures := (id,c)::t.extra.closures}})

def generator (h : Memory) (v : Option Datum) : ObjectId × Memory :=
  let target := h.nodes.length+3
  let (n,h) := install h (.gen target false)
  let (r,h) := install h (.gen target true)
  let (p,h) := h.allocate {prototype := some iterProto,properties := [(nextKey,hidden n),(returnKey,hidden r)]}
  let (id,h) := h.allocate {prototype := some p}
  (id,{h with extra := {h.extra with bodies := (id,v)::h.extra.bodies}})

def closable (h : Memory) : ObjectId × Memory :=
  let (n,t) := install h .throwing
  let (r,t) := install t (.closeFlag (h.nodes.length + 2))
  t.allocate {prototype := some iterProto,properties :=
    [(nextKey,.accessor (some n) none true true),(returnKey,.fresh (.object r))]}

def logged (h : Memory) (label : Text) : ObjectId × Memory :=
  let (n,t) := install h (.logGetter (h.nodes.length + 1) label)
  t.allocate {prototype := some rootProto,properties :=
    [(nextKey,.accessor (some n) none true true)]}

def coercible (h : Memory) (body : ConversionBody) : ObjectId × Memory :=
  let (n,t) := install h (.valueOf (h.nodes.length+1) body)
  let d := match body with
    | .getError _ => Descriptor.accessor (some n) none true true
    | _ => Descriptor.fresh (.object n)
  t.allocate {prototype := some rootProto,properties := [(Conversion.valueOfKey,d)]}

def poison (h : Memory) : Option Memory := do
  let (getter,t) := install h .throwing
  let o ← t.node numberProto
  let z ← Properties.define o nextKey {getter := some (some getter)}
  return t.setNode numberProto z

theorem poisoned {h t} (ok : poison h = some t) :
    ∃ fn u o z, install h .throwing = (fn,u) ∧ u.node numberProto = some o ∧
      Properties.Applied o nextKey {getter := some (some fn)} z ∧ t = u.setNode numberProto z := by
  unfold poison at ok
  cases added : install h .throwing with
  | mk fn u =>
    rw [added] at ok
    obtain ⟨o,hit,rest⟩ := unpack ok
    obtain ⟨z,defined,eq⟩ := unpack rest
    cases eq
    exact ⟨fn,u,o,z,rfl,hit,Properties.define_iff.mp defined,rfl⟩

def termValue : Term → Option V
  | .primitive d => some (.primitive d)
  | .maximum plusOne => do
    let max := Number.ofNat ArraySearch.limit
    let n ← if plusOne then Compound.ArithmeticNumber.sum max (.ofNat 1) else some max
    return .primitive (.number n)

theorem exact_addition :
    termValue (.maximum true) = some (.primitive (.number (.ofNat (2^53)))) := by
  decide +kernel
end JsProof.Test262.IteratorGuard
