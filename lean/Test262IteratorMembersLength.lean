import Test262IteratorMembersSpecies

/-!
The Array prototype is an array exotic object. The helper's explicit
positive trial grows length, reads it back, restores the old length and
checks that deletion fails. No integer-indexed keys can be lost in this
realm. The proof covers every legal positive trial, independently of the
reader limit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)

def expanded (n : Nat) : Object := Arrays.withLength proto n true
def changed (n : Nat) : World := {start with heap:=start.heap.setNode protoId (expanded n)}

structure Trial (x : Datum) (n : Nat) (h : World) : Prop where
  roots : Roots start
  observed : Reads start protoId lengthKey (.primitive x)
  owner : start.heap.node protoId = some proto
  attributes : proto.own lengthKey = some (Arrays.lengthDesc 0 true)
  hidden : ¬ Properties.Enumerates start.heap protoId lengthKey
  converted : Arrays.asLength (.ofNat n) = some n
  distinct : 0 < n
  grew : Arrays.resize proto 0 n = (true,expanded n)
  written : (changed n).heap.node protoId = some (expanded n)
  verified : Reads (changed n) protoId lengthKey (num n)
  restored : Arrays.resize (expanded n) n 0 = (true,proto)
  permanent : Properties.delete start.heap protoId lengthKey = some (.normal false,h.heap)
  final : h = start

theorem tested_length {n : Nat} (pos : 0 < n) (fits : n ≤ Arrays.maxLength) :
    Trial (.number (.ofNat 0)) n start := by
  refine ⟨roots _ _,get_iff.mpr rfl,rfl,rfl,?_,Arrays.asLength_natural fits,pos,
    Arrays.resize_grow (Nat.zero_le n) _,rfl,get_iff.mpr rfl,?_,rfl,rfl⟩
  · exact GeneratorMeta.hidden_own (o:=proto) (v:=num 0) (w:=true) (c:=false) rfl rfl
  · cases n with
    | zero => cases pos
    | succ n => rfl

def lengthTest (x : Datum) (n : Nat) : Option World :=
  if x = .number (.ofNat 0) ∧ 0 < n ∧ n ≤ Arrays.maxLength then some start else none

theorem checked_length {x n z} (ok : lengthTest x n = some z) : Trial x n z := by
  unfold lengthTest at ok
  split at ok
  · next valid =>
    obtain ⟨rfl,pos,fit⟩ := valid
    cases ok
    exact tested_length pos fit
  · cases ok
end JsProof.Test262.IteratorMembers
