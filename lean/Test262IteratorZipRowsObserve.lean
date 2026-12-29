import Test262IteratorZipRowsProbe

/-!
Read values by ordinary property search. Object.keys, Object.values,
Reflect.ownKeys and the in operator have distinct observations. A
matrix comparison uses the original source columns, separately indexed
from the materialized rows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipRows
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)


def enumerableKey (obj : Object) (k : Key) : Bool :=
  match k,obj.own k with
  | .string _,some (.data _ _ e _) | .string _,some (.accessor _ _ e _) => e
  | _,_ => false

def keysOf (heap : Memory) (id : ObjectId) (own : Bool) : Option (List Key) := do
  let obj ← heap.node id
  if own then return obj.ownKeys
  return obj.ownKeys.filter (enumerableKey obj)

def readAll (h : Memory) (id : ObjectId) : List Key → Option (List V)
  | [] => some []
  | k::ks => do
    let v ← Indexed.read h id k
    return v :: (← readAll h id ks)

inductive ReadAll (h : Memory) (id : ObjectId) : List Key → List V → Prop where
  | empty : ReadAll h id [] []
  | cons (read : ∀ call, Get call h id k (.object id) h.nodes.length (.normal v,h))
      (rest : ReadAll h id ks vs) : ReadAll h id (k::ks) (v::vs)

theorem read_all {h i ks vs} (ok : readAll h i ks = some vs) : ReadAll h i ks vs := by
  induction ks generalizing vs with
  | nil => cases ok;exact .empty
  | cons k ks ih =>
    obtain ⟨v,read,rest⟩ := unpack ok
    obtain ⟨tail,ran,eq⟩ := unpack rest
    cases eq
    exact .cons (Indexed.get_data read) (ih ran)

def cmp (s : Snapshot) (row : ObjectId) (i j : Nat) : Bool :=
  match Indexed.read s.heap s.source (indexKey j) with
  | some (.object col) =>
    match Indexed.read s.heap col (indexKey i) with
    | some v => decide (Indexed.read s.heap row (indexKey j) = some v)
    | _ => false
  | _ => false

def matrix (s : Snapshot) : Option Unit := do
  let n ← Indexed.size s.heap s.source
  guard (decide (n ≤ 20))
  let .object first ← Indexed.read s.heap s.source (indexKey 0) | none
  guard (Indexed.size s.heap first = some s.rows.length)
  guard ((List.range s.rows.length).all fun i =>
    match Zip.atColumn s.rows i with
    | some row =>
      match s.heap.node row with
      | some obj => obj.prototype.isNone && obj.ownKeys.length == n &&
          (List.range n).all (cmp s row i)
      | _ => false
    | _ => false)

def inspect (s : Snapshot) : Check → Option Memory
  | .trace trace => do
    guard ((data s.heap).log.reverse = trace)
    return s.heap
  | .length n => do
    guard (s.rows.length = n)
    return s.heap
  | .distinct a b => do
    let i ← Zip.atColumn s.rows a
    let j ← Zip.atColumn s.rows b
    guard (i ≠ j)
    return s.heap
  | .keys i ks own => do
    let id ← Zip.atColumn s.rows i
    guard (keysOf s.heap id own = some ks)
    return s.heap
  | .allKeys ks => do
    guard (s.rows.all fun id => decide (keysOf s.heap id false = some ks))
    return s.heap
  | .values i vs array => do
    let id ← Zip.atColumn s.rows i
    let ks ← if array then do
      guard (Indexed.size s.heap id = some vs.length)
      some ((List.range vs.length).map indexKey)
    else keysOf s.heap id false
    guard (readAll s.heap id ks = some vs)
    return s.heap
  | .field i k v => do
    let id ← Zip.atColumn s.rows i
    guard (Indexed.read s.heap id k = some v)
    return s.heap
  | .contains i k expected => do
    let id ← Zip.atColumn s.rows i
    let hit ← Objects.search s.heap id k s.heap.nodes.length
    guard (hit.isSome = expected)
    return s.heap
  | .matrix => do
    matrix s
    return s.heap
  | .plain expected => do
    let id ← Zip.atColumn s.rows 0
    let obj ← s.heap.node id
    guard (obj.prototype.isNone && obj.extensible)
    guard (decide (obj.ownKeys = expected.map Prod.fst))
    guard (decide (readAll s.heap id obj.ownKeys = some (expected.map Prod.snd)))
    probeAll id expected s.heap

theorem inspected {s xs t} (ok : inspect s (.plain xs) = some t) :
    ∃ i obj, Zip.atColumn s.rows 0 = some i ∧ s.heap.node i = some obj ∧
      (obj.prototype.isNone && obj.extensible) = true ∧ obj.ownKeys = xs.map Prod.fst ∧
      ReadAll s.heap i obj.ownKeys (xs.map Prod.snd) ∧ ProbedAll i xs s.heap t := by
  obtain ⟨i,id,ok⟩ := unpack ok
  obtain ⟨obj,node,ok⟩ := unpack ok
  obtain ⟨_,fresh,ok⟩ := unpack ok
  obtain ⟨_,keys,ok⟩ := unpack ok
  obtain ⟨_,items,ok⟩ := unpack ok
  exact ⟨i,obj,id,node,guarded fresh,of_decide_eq_true (guarded keys),read_all (of_decide_eq_true (guarded items)),probe_all ok⟩

end JsProof.Test262.IteratorZipRows
