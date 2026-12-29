import Test262ProxyNamesRealm

/-!
Compare the key array as a dense indexed result, keeping symbols
as identities. Object.keys visits descriptors of string keys and
never reads accessor values. Reflect.ownKeys keeps the trap's order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyNames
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
open ProxyQuery (privateKey)

def arrays (p : Program) := match p.observation with | .names .. => false | _ => true

def test (h : StoreM) (i : ObjectId) (k : Key) (v : V) :=
  match getThrough h i k with
  | some actual => Properties.same actual v
  | none => false

def items (h : StoreM) (i j : ObjectId) (pos : Nat) : List Key → Bool
  | [] => true
  | k::ks =>
    test h i (indexKey pos) (Presence.keyValue k) &&
    test h j (indexKey pos) (Presence.keyValue k) &&
    items h i j (pos+1) ks

def compare (h : StoreM) (actual expected : List Key) (result : Bool) :=
  let (i,t) := h.allocate (asArray actual)
  let (j,u) := if result then (resultId,t) else t.allocate (asArray expected)
  test u i lengthKey (num expected.length) && test u j lengthKey (num expected.length) &&
    items u i j 0 expected

def byName (h : StoreM) (ks : List Key) (a b : Text) (n : Nat) :=
  let (i,t) := h.allocate (asArray (strings ks))
  test t i (indexKey 0) (.primitive (.text a)) &&
    test t i (indexKey 1) (.primitive (.text b)) && test t i lengthKey (num n)

def check (p : Program) (ks : List Key) (h : StoreM) : Bool :=
  match p.observation with
  | .reflect want => compare h ks want false
  | .result =>
    match p.model with
    | .active want => compare h ks want true
    | _ => false
  | .enumerable want =>
    match collect h p.exposed ks with
    | some (actual,t) => compare t actual want false
    | _ => false
  | .names a b n => byName h ks a b n

def Seen (p : Program) (ks : List Key) (h : StoreM) : Prop :=
  match p.observation with
  | .enumerable want =>
    ∃ actual t, Collected p.exposed h ks actual t ∧ compare t actual want false = true
  | _ => check p ks h = true

theorem observed {p ks h} (ok : check p ks h = true) : Seen p ks h := by
  cases op : p.observation with
  | enumerable want =>
    rw [check,op] at ok
    rw [Seen,op]
    dsimp only at ok
    split at ok
    next actual t ran => exact ⟨actual,t,collected ran,ok⟩
    · contradiction
  | _ => rw [Seen,op];exact ok

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (arrays p = helpers) &&
    match realm p with
    | none => false
    | some h =>
      match Names.run (api p.model) 3 h p.exposed with
      | some (.normal ks,t) => check p ks t
      | _ => false

def Passed (helpers : Bool) (p : Program) : Prop :=
  arrays p = helpers ∧ ∃ h ks t, realm p = some h ∧
    Names.Listed (api p.model) 3 h p.exposed (.normal ks,t) ∧ Seen p ks t

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨of_decide_eq_true ok.1,?_⟩
  have yes := ok.2
  split at yes
  · contradiction
  next h start =>
    split at yes
    next ks t selected => exact ⟨h,ks,t,start,Names.run_iff.mp selected,observed yes⟩
    · contradiction

end JsProof.Test262.ProxyNames
