import Test262ArraySparseSpliceCut

/-!
Bind all three power occurrences separately. In addition to the
original assertions, check the partial destination's length, first
element, missing second and third keys, and the source's preservation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseSplice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySparseExit (State Memory src handler proxy invoke plain trapStart enforce)
open ArraySparseProxy (Trap mark)
open ArraySparseExit (functionId functionProto callId arrayProto ctor stopProto throwAt sees Reads seen)
open ArraySpecies (ctorKey speciesKey)

def partialResult (p : Program) (h t : Memory) :=
  decide (h.node src = t.node src) &&
  sees t output lengthKey (num 1) &&
  sees t output (indexKey 0) (.primitive (.text p.first)) &&
  decide (search t output (indexKey 1) t.nodes.length = some none) &&
  decide (search t output (indexKey 2) t.nodes.length = some none)

structure Remaining (p : Program) (h t : Memory) : Prop where
  unchanged : h.node src = t.node src
  size : Reads t output lengthKey (num 1)
  first : Reads t output (indexKey 0) (.primitive (.text p.first))
  hole : Search t output (indexKey 1) t.nodes.length none
  rejected : Search t output (indexKey 2) t.nodes.length none

theorem remaining {p h t} (ok : partialResult p h t = true) : Remaining p h t := by
  rw [partialResult,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1.1.1.1,seen ok.1.1.1.2,seen ok.1.1.2,
    search_iff.mpr (of_decide_eq_true ok.1.2),search_iff.mpr (of_decide_eq_true ok.2)⟩

def check (p : Program) : Option Memory := do
  let h ← init p
  let amount ← p.count.resolve
  let n ← p.size.resolve
  let t ← cut n amount h
  let want ← p.want.resolve
  guard (decide (t.extra.length = some ArraySearch.limit ∧
    Number.ofNat ArraySearch.limit = want))
  guard (decide (t.extra.log.reverse = p.messages))
  guard (partialResult p h t)
  return t

def verify (p : Program) := (check p).isSome

def Passed (p : Program) : Prop :=
  ∃ h amount n t want, Ready p h ∧ p.count.Yields amount ∧ p.size.Yields n ∧
    Stopped n amount h t ∧ p.want.Yields want ∧
    t.extra.length = some ArraySearch.limit ∧ Number.ofNat ArraySearch.limit = want ∧
    t.extra.log.reverse = p.messages ∧ Remaining p h t

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  cases done : check p with
  | none => rw [verify,done] at ok;cases ok
  | some z =>
    obtain ⟨h,loaded,rest⟩ := unpack done
    obtain ⟨amount,deleteCount,rest⟩ := unpack rest
    obtain ⟨n,captured,rest⟩ := unpack rest
    obtain ⟨t,ran,rest⟩ := unpack rest
    obtain ⟨want,required,rest⟩ := unpack rest
    obtain ⟨_,test,rest⟩ := unpack rest
    obtain ⟨id,value⟩ := of_decide_eq_true (guarded test)
    obtain ⟨_,logs,rest⟩ := unpack rest
    obtain ⟨_,final,_⟩ := unpack rest
    exact ⟨h,amount,n,t,want,ready loaded,Size.yields deleteCount,Size.yields captured,
      stopped ran,Size.yields required,id,value,of_decide_eq_true (guarded logs),
      remaining (guarded final)⟩

end JsProof.Test262.ArraySparseSplice
