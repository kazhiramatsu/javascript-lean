import ObjectProxyNames
import Test262ProxyUpdateRun

/-!
The visible own-key order is computed by the underlying [[OwnPropertyKeys]].
An active ownKeys trap returns an array object whose list is read before
checking the mandatory nonconfigurable length of the target array.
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

inductive Model where
  | wrapper (s : Text) (v : V)
  | mixed (a b : Key) (first second last : V)
  | pair (a b : V)
  | active (keys : List Key)
  deriving Lean.ToExpr, Repr

def Model.object : Model → Object
  | .wrapper s _ => box s
  | .mixed a b x y z =>
    (((plain.put (key "foo") (.fresh x)).put a (.fresh y)).put
      (key "bar") (.accessor (some getterId) none true true)).put b (.fresh z)
  | .pair x y => (plain.put (key "foo") (.fresh x)).put (key "bar") (.fresh y)
  | .active _ => Forward.listObject arrayProto []

def asArray (xs : List Key) := Forward.listObject arrayProto (xs.map Presence.keyValue)

def Model.result : Model → Object
  | .active xs => asArray xs
  | _ => plain

inductive Observation where
  | reflect (expected : List Key)
  | enumerable (expected : List Key)
  | result
  | names (first second : Text) (count : Nat)
  deriving Lean.ToExpr, Repr

structure Program where
  model : Model
  entry : Entry
  observation : Observation
  nested : Bool := true
  deriving Lean.ToExpr, Repr

def Program.inner (p : Program) : Entry :=
  match p.model with
  | .active _ => .trap "ownKeys"
  | _ => if p.nested then .absent else p.entry

def Program.outer (p : Program) := if p.nested then p.entry else Entry.absent

def Program.exposed (p : Program) := if p.nested then outerId else innerId

def realm (p : Program) : Option StoreM := do
  let h := initial ({} : Memory) p.model.object p.inner p.outer plain plain p.model.result extras
  match p.model with
  | .wrapper _ v =>
    let (.normal true,t) ← Objects.set ProxyForward.inert h targetId privateKey v
      (.object targetId) h.nodes.length | none
    return t
  | _ => return h

def trap (m : Model) (h : StoreM) (f : ObjectId) (self : V) (args : List V) :
    Option (Outcome Memory V) := do
  let .active _ := m | none
  guard (f = trapId ∧ self = .object handlerId ∧ args = [.object targetId])
  return (.normal (.object resultId),h)

def api (m : Model) : Names.API Memory :=
  ⟨links,ProxyForward.lookup "ownKeys",trap m,KeyList.numeric ProxyForward.inert,256⟩

def collect (h : StoreM) (id : ObjectId) : List Key → Option (List Key × StoreM)
  | [] => some ([],h)
  | .symbol _::xs => collect h id xs
  | .string k::xs => do
    let (.normal d,t) ← Mutations.own (ProxyUpdate.ops .pair links) 3 (.string k) h id | none
    let (ys,u) ← collect t id xs
    return (if d.any Descriptor.enumerable then Key.string k :: ys else ys,u)

def strings (ks : List Key) := ks.filter fun k => match k with
  | .string _ => true
  | .symbol _ => false

inductive Collected (id : ObjectId) : StoreM → List Key → List Key → StoreM → Prop where
  | done : Collected id h [] [] h
  | symbol : Collected id h xs ys t → Collected id h (.symbol k::xs) ys t
  | descriptor : Mutations.own (ProxyUpdate.ops .pair links) 3 (.string k) h id =
      some (.normal d,t) → Collected id t xs ys u →
    Collected id h (.string k::xs) (if d.any Descriptor.enumerable then Key.string k :: ys else ys) u

theorem collected {id h xs ys t} (ok : collect h id xs = some (ys,t)) :
    Collected id h xs ys t := by
  induction xs generalizing h ys t with
  | nil => cases ok;exact .done
  | cons k xs ih =>
    cases k with
    | symbol => exact .symbol (ih ok)
    | string k =>
      rw [collect] at ok
      obtain ⟨⟨status,u⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
      cases status with
      | typeError | throwValue => cases ok
      | normal d =>
        obtain ⟨⟨tail,z⟩,ran,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        exact .descriptor got (ih ran)

end JsProof.Test262.ProxyNames
