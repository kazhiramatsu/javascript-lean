import Test262ProxyInspectRealm
import Test262DescriptorProbe

/-!
Checks from propertyHelper.js on the projected objects. Enumeration
first requires the own string key to be present. There are no enumerable
inherited names. The only virtual properties in this fragment are on
empty targets, and the getOwnPropertyDescriptor callback is passive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyInspect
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
open ProxyUpdate (StoreM Memory)
open Objects.Properties (Fields)

def own (m : Model) (h : StoreM) (id : ObjectId) (k : Key) :
    Option (Option Descriptor × StoreM) :=
  match Mutations.own (ops m) 3 k h id with
  | some (.normal d,t) => some (d,t)
  | _ => none

theorem reported {m h id k d t} (ok : own m h id k = some (d,t)) :
    Mutations.Reported (ops m) 3 k h id (.normal d,t) := by
  rw [own] at ok
  split at ok
  next _ _ hit =>
    cases ok
    exact Mutations.reported_iff.mp hit
  · cases ok

def read (m : Model) (h : StoreM) (id : ObjectId) (k : Key) : Option (V × StoreM) := do
  let (.normal v,t) ← readThrough k (.object id) (access m) h id | none
  return (v,t)

def equalTo (m : Model) (h : StoreM) (id : ObjectId) (k : Key) (expected : V) : Option StoreM := do
  let (v,t) ← read m h id k
  guard (Properties.same v expected)
  return t

def keys : Proxies.Direct Memory (List Key) :=
  through links (ProxyForward.lookup "ownKeys") Integrity.ordinary.keys (fun _ _ _ _ => none) 3

def enumerable (m : Model) (h : StoreM) (id : ObjectId) (k : Key) : Option (Bool × StoreM) := do
  let .string _ := k | none
  let (.normal xs,t) ← keys h id | none
  if !xs.contains k then return (false,t)
  let (desc,u) ← own m t id k
  if !(desc.any Descriptor.enumerable) then return (false,u)
  let (ownD,v) ← own m u id k
  if ownD.isNone then return (false,v)
  let (final,z) ← own m v id k
  return (final.any Descriptor.enumerable,z)

def trial (m : Model) (k : Key) (old : V) : Option V := do
  if let .array _ := m then
    if k = lengthKey then
      let .primitive (.number n) := old | none
      let length ← Arrays.asLength n
      return num (length+1)
  DescriptorScripts.trial old

def attempt (m : Model) (id : ObjectId) (k : Key) (v : V) (h : StoreM) : Option StoreM :=
  match Mutations.write (ops m) 3 3 id k v h id with
  | some (.normal _,t) => some t
  | _ => none

def writable (m : Model) (id : ObjectId) (k : Key) (h : StoreM) : Option (Bool × StoreM) := do
  let (some _,a) ← own m h id k | none
  let (old,b) ← read m a id k
  let value ← trial m k old
  let changed ← attempt m id k value b
  let (seen,u) ← read m changed id k
  if Properties.same seen value then
    let (.normal true,t) ← Mutations.write (ops m) 3 3 id k old u id | none
    return (true,t)
  return (false,u)

def configurable (m : Model) (id : ObjectId) (k : Key) (h : StoreM) : Option (Bool × StoreM) := do
  let (.normal _,changed) ← Mutations.remove (ops m) 3 k h id | none
  let (d,t) ← own m changed id k
  return (d.isNone,t)

theorem probed {m id k h b t} (ok : configurable m id k h = some (b,t)) :
    ∃ result u d, Mutations.remove (ops m) 3 k h id = some (.normal result,u) ∧
      Mutations.Reported (ops m) 3 k u id (.normal d,t) ∧ d.isNone = b := by
  unfold configurable at ok
  obtain ⟨⟨out,u⟩,done,ok⟩ := Assign.bind_some_iff.mp ok
  cases out with
  | typeError | throwValue => cases ok
  | normal result =>
    obtain ⟨⟨d,t⟩,seen,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact ⟨result,u,d,done,reported seen,rfl⟩

end JsProof.Test262.ProxyInspect
