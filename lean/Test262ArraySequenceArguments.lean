import Test262ArraySequenceIntrinsic

/-!
Every argument contributes an own, writable, enumerable and
configurable indexed field. Lookup is related by induction to the
actual descriptors of the created array. The numeric singleton
constructor has a different meaning and is excluded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySequence
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorBuild.Id (root arrayProto arrayCtor)
open ArrayOf (initial globalId)
open Assign (lengthKey indexKey)
open CountedLoop (Declared Runs Finished Along value)
open TopLevel (Env)
open Arrays

def actual (xs : List Nat) := xs.map value

def atIndex : List Nat → Nat → Option Nat
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => atIndex xs n

def assembled (xs : List Nat) := build (some arrayProto) xs.length ((actual xs).map some)

variable {xs : List Nat} {n i : Nat}

theorem item_iff (xs : List Nat) (n : Nat) :
    slot ((actual xs).map some) n = (atIndex xs n).map value := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ j => exact ih j

theorem inside (lt : i < xs.length) : ∃ x, atIndex xs i = some x := by
  induction xs generalizing i with
  | nil => cases lt
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ j => exact ih (Nat.lt_of_succ_lt_succ lt)

theorem populated (multi : 2 ≤ xs.length) (small : xs.length ≤ maxLength) :
    Constructs (some arrayProto) (actual xs) (some (assembled xs)) := by
  have len : (actual xs).length = xs.length := List.length_map value
  have separate : ¬ numeric (actual xs) := by
    rintro ⟨x,one⟩
    rw [← len,one] at multi
    exact Nat.not_succ_le_self _ multi
  have proof := Constructs.items (proto:=some arrayProto) separate (len ▸ small)
  rw [len] at proof
  exact proof

theorem lookup (small : xs.length ≤ maxLength) (lt : i < xs.length) :
    (assembled xs).own (indexKey i) = ((atIndex xs i).map value).map Descriptor.fresh := by
  have fit : ((actual xs).map some).length ≤ maxLength := by
    rw [List.length_map,actual,List.length_map]
    exact small
  rw [assembled,build_slot _ _ fit (Nat.lt_of_lt_of_le lt small),item_iff]

theorem result {x} (small : xs.length ≤ maxLength) (lt : i < xs.length)
    (ok : atIndex xs i = some x) :
    (assembled xs).own (indexKey i) = some (.fresh (value x)) := by
  rw [lookup small lt,ok];rfl

def compared (i n : Nat) := (Number.ofNat n).strictEqual (Number.ofNat i)

def currentResult (xs : List Nat) : Nat → Option Bool
  | 0 => none
  | i+1 => (atIndex xs i).map (compared i)

inductive Body (o : Object) (i : Nat) : Option Bool → Option Bool → Prop where
  | same : o.own (indexKey i) = some (.fresh (value x)) → compared i x = true →
      Body o i prior (some true)
  | different : o.own (indexKey i) = some (.fresh (value x)) → compared i x = false →
      Body o i prior (some false)

theorem checked (small : xs.length ≤ maxLength) (within : n ≤ xs.length) :
    Along n (Body (assembled xs)) (currentResult xs) := by
  intro i lt
  have bound := Nat.lt_of_lt_of_le lt within
  obtain ⟨x,hit⟩ := inside bound
  have read := result small bound hit
  rw [currentResult,hit,Option.map_some]
  cases ok : compared i x with
  | false => exact .different read ok
  | true => exact .same read ok
end JsProof.Test262.ArraySequence
