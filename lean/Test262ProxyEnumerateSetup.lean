import Test262ProxyNamesRealm
import ObjectIteratorIndexedDrain

/-!
Proxy enumeration order is not fixed by §14.7.5.9. Compute the order
of CreateForInIterator for a transparent Proxy over a dense Array, then
expose the dependence of the assertion on that order separately. The
handler's legacy enumerate method is installed as a throwing method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEnumerate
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
open Objects.Iteration

structure Program where
  elements : List Nat
  names : List Key
  values : List V
  steps : List (V × Bool)
  deriving Lean.ToExpr, Repr

def iteratorKey := Key.symbol Symbols.Constant.iterator.id
def valuesId := otherId
def nextId := contextId
def iterProto := resultId

def arrayPrototype :=
  (Arrays.build (some objectProto) 0 []).put iteratorKey (.data (.object valuesId) true false true)

def iteratorPrototype :=
  plain.put (key "next") (.data (.object nextId) true false true)

def realm (xs : List Nat) : StoreM :=
  let h := initial ({} : Memory) (listObject arrayProto (xs.map num))
    (.trap "enumerate") .absent (fn functionProto "next" 0)
    (fn functionProto "values" 0) iteratorPrototype
  h.setNode arrayProto arrayPrototype

def legacy (h : StoreM) (f : ObjectId) : Option (Outcome Memory V) :=
  if f = trapId then
    let (id,t) := h.allocate plain
    some (.throwValue (.object id),t)
  else none

def Hook (h : StoreM) : Prop :=
  (∃ u, ProxyForward.lookup "enumerate" h handlerId = some (.normal (some trapId),u)) ∧
    ∃ id t, legacy h trapId = some (.throwValue (.object id),t)

def present (h : StoreM) :=
  match ProxyForward.lookup "enumerate" h handlerId with
  | some (.normal (some f),_) => decide (f = trapId)
  | _ => false

theorem has_legacy {h} (ok : present h = true) : Hook h := by
  rw [present] at ok
  split at ok
  next f t got =>
    rw [of_decide_eq_true ok] at got
    exact ⟨⟨t,got⟩,⟨_,_,rfl⟩⟩
  · contradiction

def passed (m : String) (h : StoreM) :=
  match ProxyForward.lookup m h handlerId with
  | some (.normal none,_) => true
  | _ => false

def methods := ["ownKeys","getOwnPropertyDescriptor","getPrototypeOf","get"]

def visible (h : StoreM) (i : ObjectId) : Option (List Key) := do
  let o ← h.node i
  return o.ownKeys.filter (fun k => match k with
    | .symbol _ => false
    | .string _ => (o.own k).any Descriptor.enumerable)

def inherited (h : StoreM) : Bool :=
  decide (visible h arrayProto = some [] ∧ visible h objectProto = some [])

def parent : Proxies.Direct Memory (Option ObjectId) :=
  through links (ProxyForward.lookup "getPrototypeOf")
    (fun h i => (h.node i).map fun o => (.normal o.prototype,h)) (fun _ _ _ _ => none) 3

def api : Names.API Memory :=
  ⟨links,ProxyForward.lookup "ownKeys",(fun _ _ _ _ => none),KeyList.numeric ProxyForward.inert,0⟩

def enumerate (h : StoreM) : Option (List Key × StoreM) := do
  let (.normal ks,t) ← Names.run api 3 h innerId | none
  let (found,u) ← ProxyNames.collect t innerId ks
  let (.normal (some proto),v) ← parent u innerId | none
  guard (proto = arrayProto ∧ inherited v = true)
  return (found,v)

def Enumerated (h : StoreM) (names : List Key) (v : StoreM) :=
  ∃ ks t u, Names.Listed api 3 h innerId (.normal ks,t) ∧
    ProxyNames.Collected innerId t ks names u ∧
    parent u innerId = some (.normal (some arrayProto),v) ∧ inherited v = true

theorem enumerated {h names t} (ok : enumerate h = some (names,t)) : Enumerated h names t := by
  unfold enumerate at ok
  obtain ⟨⟨answer,a⟩,got,ok⟩ := Assign.bind_some_iff.mp ok
  cases answer with
  | typeError | throwValue => cases ok
  | normal ks =>
    obtain ⟨⟨found,b⟩,collected,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨out,v⟩,up,ok⟩ := Assign.bind_some_iff.mp ok
    cases out with
    | typeError | throwValue => cases ok
    | normal proto =>
      cases proto with
      | none => cases ok
      | some id =>
        obtain ⟨_,good,ok⟩ := Assign.bind_some_iff.mp ok
        have yes : id = arrayProto ∧ inherited v = true := by
          by_cases test : id = arrayProto ∧ inherited v = true
          · exact test
          · unfold guard at good
            rw [ite_eq_right test] at good
            cases good
        cases ok
        rw [yes.1] at up
        exact ⟨_,_,_,Names.run_iff.mp got,ProxyNames.collected collected,up,yes.2⟩

end JsProof.Test262.ProxyEnumerate
