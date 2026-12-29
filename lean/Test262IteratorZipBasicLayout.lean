import Test262IteratorZipBasicLength

/-!
Exact JS result layouts for the harness's zero to three inputs.
Array and keyed rows are created by the same finishResults as the
general joint-iteration implementation. Fields are checked against
the expected keys in insertion order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 700000

def prop (i : Nat) : Key := .string (ascii "prop_" ++ (Nat.toDigits 10 i).map Char.toNat)

def rowKeys (keyed : Bool) (n : Nat) : List Key :=
  (List.range n).map (if keyed then prop else indexKey)

def fields (keyed : Bool) (vs : List V) : Cells := (rowKeys keyed vs.length).zip vs

def format (keyed : Bool) (n : Nat) :=
  if keyed then Zip.Format.keyed (rowKeys true n) else .array arrayProto

def shape (keyed : Bool) (vs : List V) : Object :=
  if keyed then {properties := (fields true vs).map fun p => (p.1,.fresh p.2)}
  else packed vs

def slots (n : Nat) (o : Object) : Cells → Prop
  | [] => True
  | (.symbol _,_)::_ => False
  | (.string s,v)::rest =>
    o.own (.string s) = some (.fresh v) ∧ Arrays.eligible n (.string s) = false ∧
      slots n o rest

def fullKeys (keyed : Bool) (n : Nat) :=
  if keyed then rowKeys true n else rowKeys false n ++ [lengthKey]

structure Layout (keyed : Bool) (vs : List V) : Prop where
  created : Zip.make (format keyed vs.length) vs = some (shape keyed vs)
  extensible : (shape keyed vs).extensible = true
  prototype : (shape keyed vs).prototype = if keyed then none else some arrayProto
  keys : (shape keyed vs).ownKeys = fullKeys keyed vs.length
  distinct : ((fields keyed vs).map Prod.fst).Nodup
  contents : slots vs.length (shape keyed vs) (fields keyed vs)
  values : (fields keyed vs).map Prod.snd = vs
  length : keyed = false → LengthOK (shape keyed vs) vs.length

private theorem array_slot (vs : List V) (i : Nat) (v : V)
    (made : Zip.make (.array arrayProto) vs = some (packed vs))
    (bound : i < Arrays.maxLength)
    (cell : Arrays.slot (vs.map some) i = some v) :
    (packed vs).own (indexKey i) = some (.fresh v) := by
  rw [Arrays.literal_slot (xs := vs.map some) (proto := some arrayProto) made i bound,cell]
  rfl

private theorem keyed_slot (vs : List V) (i : Nat) (v : V)
    (made : Zip.make (format true vs.length) vs = some (shape true vs))
    (name : atColumn (rowKeys true vs.length) i = some (prop i))
    (value : atColumn vs i = some v) :
    (shape true vs).own (prop i) = some (.fresh v) :=
  (Zip.keyed_order (xs := rowKeys true vs.length) made).2.2 i _ _ name value

private theorem empty (k : Bool) : Layout k [] := by
  cases k with
  | false => exact ⟨rfl,rfl,rfl,rfl,by decide,trivial,rfl,fun _ => packed_length (by decide)⟩
  | true => exact ⟨rfl,rfl,rfl,rfl,by decide,trivial,rfl,by intro h;cases h⟩

private theorem make1 :
    (fun (a : V) => Zip.make (format true 1) [a]) =
    (fun (a : V) => some (shape true [a])) := by kernel_rfl

private theorem width1 (k : Bool) (a : V) : Layout k [a] := by
  cases k with
  | false =>
    exact ⟨rfl,rfl,rfl,rfl,by change (rowKeys false 1).Nodup;decide,
      ⟨array_slot [a] 0 a rfl (by decide) rfl, by change Arrays.eligible 1 (indexKey 0) = false;kernel_rfl,
        trivial⟩,rfl,
      fun _ => packed_length (by change 1 ≤ 3;decide)⟩
  | true =>
    have made : Zip.make (format true [a].length) [a] = some (shape true [a]) :=
      (congrFun make1 a)
    exact ⟨made,rfl,rfl,rfl,by change (rowKeys true 1).Nodup;decide,
      ⟨keyed_slot [a] 0 a made rfl rfl, by change Arrays.eligible 1 (prop 0) = false;kernel_rfl,
        trivial⟩,rfl,
      by intro h;cases h⟩

private theorem make2 :
    (fun (a b : V) => Zip.make (format true 2) [a,b]) =
    (fun (a b : V) => some (shape true [a,b])) := by kernel_rfl

private theorem width2 (k : Bool) (a b : V) : Layout k [a,b] := by
  cases k with
  | false =>
    exact ⟨rfl,rfl,rfl,rfl,by change (rowKeys false 2).Nodup;decide,
      ⟨array_slot [a,b] 0 a rfl (by decide) rfl, by change Arrays.eligible 2 (indexKey 0) = false;kernel_rfl,
        ⟨array_slot [a,b] 1 b rfl (by decide) rfl, by change Arrays.eligible 2 (indexKey 1) = false;kernel_rfl,
        trivial⟩⟩,rfl,
      fun _ => packed_length (by change 2 ≤ 3;decide)⟩
  | true =>
    have made : Zip.make (format true [a,b].length) [a,b] = some (shape true [a,b]) :=
      (congrFun (congrFun make2 a) b)
    exact ⟨made,rfl,rfl,rfl,by change (rowKeys true 2).Nodup;decide,
      ⟨keyed_slot [a,b] 0 a made rfl rfl, by change Arrays.eligible 2 (prop 0) = false;kernel_rfl,
        ⟨keyed_slot [a,b] 1 b made rfl rfl, by change Arrays.eligible 2 (prop 1) = false;kernel_rfl,
        trivial⟩⟩,rfl,
      by intro h;cases h⟩

private theorem make3 :
    (fun (a b c : V) => Zip.make (format true 3) [a,b,c]) =
    (fun (a b c : V) => some (shape true [a,b,c])) := by kernel_rfl

private theorem width3 (k : Bool) (a b c : V) : Layout k [a,b,c] := by
  cases k with
  | false =>
    exact ⟨rfl,rfl,rfl,rfl,by change (rowKeys false 3).Nodup;decide,
      ⟨array_slot [a,b,c] 0 a rfl (by decide) rfl, by change Arrays.eligible 3 (indexKey 0) = false;kernel_rfl,
        ⟨array_slot [a,b,c] 1 b rfl (by decide) rfl, by change Arrays.eligible 3 (indexKey 1) = false;kernel_rfl,
        ⟨array_slot [a,b,c] 2 c rfl (by decide) rfl, by change Arrays.eligible 3 (indexKey 2) = false;kernel_rfl,
        trivial⟩⟩⟩,rfl,
      fun _ => packed_length (by change 3 ≤ 3;decide)⟩
  | true =>
    have made : Zip.make (format true [a,b,c].length) [a,b,c] = some (shape true [a,b,c]) :=
      (congrFun (congrFun (congrFun make3 a) b) c)
    exact ⟨made,rfl,rfl,rfl,by change (rowKeys true 3).Nodup;decide,
      ⟨keyed_slot [a,b,c] 0 a made rfl rfl, by change Arrays.eligible 3 (prop 0) = false;kernel_rfl,
        ⟨keyed_slot [a,b,c] 1 b made rfl rfl, by change Arrays.eligible 3 (prop 1) = false;kernel_rfl,
        ⟨keyed_slot [a,b,c] 2 c made rfl rfl, by change Arrays.eligible 3 (prop 2) = false;kernel_rfl,
        trivial⟩⟩⟩,rfl,
      by intro h;cases h⟩

theorem layout {vs : List V} (keyed : Bool) (small : vs.length ≤ 3) : Layout keyed vs := by
  cases vs with
  | nil => exact empty _
  | cons a vs =>
    cases vs with
    | nil => exact width1 _ _
    | cons b vs =>
      cases vs with
      | nil => exact width2 _ _ _
      | cons c vs =>
        cases vs with
        | nil => exact width3 _ _ _ _
        | cons =>
          have no := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ small))
          cases no

end JsProof.Test262.IteratorZipBasic
