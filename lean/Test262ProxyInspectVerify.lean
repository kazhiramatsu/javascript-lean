import Test262ProxyInspectProbe

/-!
A descriptor expectation may omit individual fields. The pinned
verifyProperty accepts get and set fields but does not compare accessor
identities. It does compare the original data value, perform a read,
probe enumeration and writability, and finally attempt deletion.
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

theorem attempted {m id k v h t} (ok : attempt m id k v h = some t) :
    ∃ b, Mutations.Written (ops m) 3 3 id k v h id (.normal b,t) := by
  rw [attempt] at ok
  cases run : Mutations.write (ops m) 3 3 id k v h id with
  | none => rw [run] at ok;cases ok
  | some result =>
    rw [run] at ok
    obtain ⟨status,u⟩ := result
    cases status with
    | typeError | throwValue => cases ok
    | normal b =>
      cases ok
      exact ⟨b,Mutations.write_iff.mp run⟩

theorem restored {m id k h t} (ok : writable m id k h = some (true,t)) :
    ∃ d a old b value changed u,
      Mutations.Reported (ops m) 3 k h id (.normal (some d),a) ∧
      read m a id k = some (old,b) ∧ trial m k old = some value ∧
      (∃ done, Mutations.Written (ops m) 3 3 id k value b id (.normal done,changed)) ∧
      read m changed id k = some (value,u) ∧
      Mutations.Written (ops m) 3 3 id k old u id (.normal true,t) := by
  unfold writable at ok
  obtain ⟨⟨desc,a⟩,initial,ok⟩ := Assign.bind_some_iff.mp ok
  cases desc with
  | none => cases ok
  | some d =>
    obtain ⟨⟨old,b⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨value,proposed,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨changed,wrote,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨seen,u⟩,second,ok⟩ := Assign.bind_some_iff.mp ok
    dsimp only at ok
    cases same : Properties.same seen value <;> rw [same] at ok
    · cases ok
    · obtain ⟨⟨result,final⟩,back,ok⟩ := Assign.bind_some_iff.mp ok
      cases result with
      | typeError | throwValue => cases ok
      | normal success =>
        cases success
        · cases ok
        cases ok
        rw [(Properties.same_iff _ _).mp same] at second
        exact ⟨d,a,old,b,value,changed,u,reported initial,first,proposed,attempted wrote,
          second,Mutations.write_iff.mp back⟩

def valueCheck (m : Model) (h : StoreM) (id : ObjectId) (k : Key)
    (d : Descriptor) : Option V → Option StoreM
  | none => some h
  | some v => do
    let actual := match d with | .data x .. => x | _ => Objects.Value.undef
    guard (Properties.same actual v)
    equalTo m h id k v

def enumCheck (m : Model) (h : StoreM) (id : ObjectId) (k : Key)
    (d : Descriptor) : Option Bool → Option StoreM
  | none => some h
  | some flag => do
    guard (d.enumerable = flag)
    let (seen,t) ← enumerable m h id k
    guard (seen = flag)
    return t

def writeCheck (m : Model) (h : StoreM) (id : ObjectId) (k : Key)
    (d : Descriptor) : Option Bool → Option StoreM
  | none => some h
  | some flag => do
    let .data _ w .. := d | none
    guard (w = flag)
    let (seen,t) ← writable m id k h
    guard (seen = flag)
    return t

def configCheck (m : Model) (h : StoreM) (id : ObjectId) (k : Key)
    (d : Descriptor) : Option Bool → Option StoreM
  | none => some h
  | some flag => do
    guard (d.configurable = flag)
    let (seen,t) ← configurable m id k h
    guard (seen = flag)
    return t

def Probe.expected (m : Model) (h : StoreM) : Probe → Option Fields
  | .literal fields => some fields
  | .missing => none
  | .binding => (current m h).map Fields.full

def verifyProperty (m : Model) (h : StoreM) (id : ObjectId) (k : Key)
    (expected : Probe) : Option StoreM := do
  let want := Probe.expected m h expected
  let (original,u) ← own m h id k
  match original,want with
  | none,none => return u
  | some d,some fields =>
    let (some _,a) ← own m u id k | none
    let b ← valueCheck m a id k d fields.value
    let c ← enumCheck m b id k d fields.enumerable
    let e ← writeCheck m c id k d fields.writable
    configCheck m e id k d fields.configurable
  | _,_ => none

def verifyNotWritable (m : Model) (h : StoreM) (k : Key) : Option StoreM := do
  let (some d,t) ← own m h targetId k | none
  writeCheck m t targetId k d (some false)

end JsProof.Test262.ProxyInspect
