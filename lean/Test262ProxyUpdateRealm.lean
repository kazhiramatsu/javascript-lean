import ObjectProxyMutationWrite
import Test262ProxyQueryRealm

/-!
Property assignment through a chain of proxies. The ordinary projection
covers the observed own and inherited descriptors. A materialized
String wrapper keeps the read-only character properties. Array length
updates use ArraySetLength and can delete old elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyUpdate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ProxyForward (trapId)
open ProxyQuery (getterId setterId regexp box extras sibling)
open Proxies.Forward

inductive Model where
  | number (value : Nat)
  | capture
  | pair
  | regex
  | array (items : List Nat)
  | string (value : Text)
  | function
  | log (present : Key) (initial : V)
  | count (matching : Key)
  deriving Lean.ToExpr, Repr

def Model.object : Model → Object
  | .number n => plain.put (key "attr") (.fresh (num n))
  | .capture => plain.put (key "attr") (.accessor none (some setterId) true true)
  | .pair => {prototype := some objectProto,properties := [
    (key "foo",.accessor (some getterId) none true true),
    (key "bar",.accessor none (some setterId) true true)]}
  | .regex => regexp
  | .array xs => Forward.listObject arrayProto (xs.map num)
  | .string s => box s
  | .function => fn functionProto "func" 0 [hidden "prototype" (.object otherId) true false]
  | .log k v => plain.put k (.fresh v)
  | .count _ => plain

inductive Origin where
  | direct
  | siblingChild
  | child
  deriving Lean.ToExpr, Repr

inductive Observation where
  | normal
  | strictError
  | reflect (status : Bool)
  deriving Lean.ToExpr, Repr

inductive Action where
  | assign (origin : Origin) (k : Key) (v : V) (want : Observation)
  | target (k : Key) (v : V)
  | saved (v : V)
  | context (child : Bool)
  | empty
  | prevent
  | calls (expected : Nat)
  | keys (defined : Bool) (expected : List Key)
  | reset
  deriving Lean.ToExpr, Repr

structure Section where
  model : Model
  entry : Entry
  actions : List Action
  nested : Bool := true
  deriving Lean.ToExpr, Repr

abbrev Program := List Section

structure Memory where
  seen : V := .undef
  child : Option ObjectId := none
  calls : Nat := 0
  own : List Key := []
  defined : List Key := []
  deriving Lean.ToExpr, Repr

abbrev StoreM := Heap Memory

def Section.inner (s : Section) : Entry :=
  match s.model with
  | .count _ => .trap "set"
  | .log _ _ => .trap "getOwnPropertyDescriptor"
  | _ => if s.nested then .absent else s.entry

def Section.outer (s : Section) := if s.nested then s.entry else Entry.absent

def Section.exposed (s : Section) := if s.nested then outerId else innerId

def Section.initial (s : Section) : StoreM :=
  let h := ProxyForward.initial ({} : Memory) s.model.object s.inner s.outer plain plain plain extras
  match s.model with
  | .log _ _ =>
    h.setNode handlerId ((ProxyForward.handler s.inner).put (key "defineProperty") (.fresh (.object setterId)))
  | _ => h

def defineArray (h : StoreM) (i : ObjectId) (k : Key) (d : Properties.Fields) :
    Option (Outcome Memory Bool) := do
  let o ← h.node i
  let (n,w) ← Arrays.lengthOf o
  if k = lengthKey then
    match d.value with
    | some (.primitive (.number x)) =>
      let (ok,t) ← Arrays.fromNumber o n w d x
      return (.normal ok,h.setNode i t)
    | none =>
      let (ok,t) := Arrays.ordinary o d
      return (.normal ok,h.setNode i t)
    | _ => none
  else
    match Arrays.element o n w k d with
    | none => return (.normal false,h)
    | some u => return (.normal true,h.setNode i u)

def direct (m : Model) (h : StoreM) (i : ObjectId) (k : Key) (d : Properties.Fields) :=
  match m with
  | .array _ => if i = targetId then defineArray h i k d else Integrity.ordinary.define h i k d
  | _ => Integrity.ordinary.define h i k d

def setter (m : Model) : Calls Memory := fun f self args h =>
  match args with
  | [v] =>
    if f = setterId then
      match m with
      | .capture => (.normal .undef,{h with extra.seen := self})
      | .pair => (.normal .undef,{h with extra.seen := v})
      | _ => (.typeError,h)
    else (.typeError,h)
  | _ => (.typeError,h)

theorem captures (v self : V) (h : StoreM) :
    setter .capture setterId self [v] h = (.normal .undef,{h with extra.seen := self}) := rfl

theorem saves (v self : V) (h : StoreM) :
    setter .pair setterId self [v] h = (.normal .undef,{h with extra.seen := v}) := rfl

end JsProof.Test262.ProxyUpdate
