import Test262TypedRABSpeciesSplit

/-!
The same result model covers aligned and unaligned shrink targets
between zero and eight bytes. The original assertions use all four
input/output indices, not just a summary count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed Witness SetRead)
open TypedArrays.Window (Prepared Request Span FreshCopy Refreshed Invoked)
open TypedArrays.Transfer (lane)
open DataViews (Bytes zeros pack pack_congr)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Region Image Buffer extent)
open IteratorResizeCallback (cells normalize emitted)
open TypedRABWindow (Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedSpecies (resultId outputBuffer)
open TypedRABCallback (source)
open TypedRABSlice (output)

open TypedArrays.Species (Produced)
open TypedRABSlice (current)
open TypedSpecies (selection)

open TypedRABSlice (accepts recheck verdict)
open TypedRABWindow (ops initial)
open IteratorStable (Rule Writes empty)

def Cross.valid (p : Cross) := decide (p.next ≤ 8 ∧ p.before = listed 8 ∧ p.after = listed p.next)

theorem comparison {v : Output} {n : Nat} {le : Bool}
    (len : v.witness.length = some 4)
    (get : ∀ j, j < 4 → v.get le j = .primitive (shown n j)) :
    Equal v le (listed n) := by
  have test : ∀ j, j < 4 → j < v.witness.length.getD 0 ∧
      normalize (v.get le j) = some (shown n j) := by
    intro j small
    rw [len,get _ small]
    exact ⟨small,rfl⟩
  obtain ⟨i,u⟩ := test 0 (by decide)
  obtain ⟨j,w⟩ := test 1 (by decide)
  obtain ⟨k,x⟩ := test 2 (by decide)
  obtain ⟨l,y⟩ := test 3 (by decide)
  exact ⟨len,.next i u (.next j w (.next k x (.next l y .done)))⟩

theorem halfCall (b t : Block) : Invokes tracking full .uint16 b t false (some (t.size/2)) := by
  refine .normal (created tracking .uint16 b t _ false) ⟨?_,rfl⟩
  exact Refreshed.bytes (n:=t.size/2) (by decide : 0 < full.count) (measured t)

structure Partial (p : Cross) (le : Bool) (h : Bytes) (t : Block) : Prop where
  writes : Filled le 8 8 h
  receiver : Equal (sourceView ⟨8,16,h⟩) le p.before
  started : Prepared ops (tracking.record .uint16 ⟨8,16,h⟩) Args.full.request initial
    (.normal full,initial)
  index : DataViews.toIndex (.ofNat p.next) = .ok p.next
  resized : Forwarded tracking .uint16 ⟨8,16,h⟩ t 4 p.next false
  post : t.size = p.next
  latest : (tracking.record .uint16 t).length = some (p.next/2)
  invoked : Invokes tracking full .uint16 ⟨8,16,h⟩ t false (some (p.next/2))
  bytes : FreshCopy (tracking.record .uint16 t) (fresh .uint16 4)
      full (p.next/2) t.data (copied t).data
  returned : Equal (copied t) le p.after
  excluded : ∀ i, p.next/2 ≤ i → i < 4 →
    (copied t).get le i = .primitive (.number (.ofNat 0))

theorem partialCase {p : Cross} (ok : p.valid = true) (le : Bool) :
    ∃ h t, Partial p le h t := by
  obtain ⟨bound,pre,post⟩ := of_decide_eq_true ok
  obtain ⟨h,stores,all⟩ := filled le (Nat.le_refl 8)
  let b : Block := ⟨8,16,h⟩
  let t := Resizable.resized 0 b p.next
  have run : Resize 0 b p.next true (true,t) :=
    .transferred (Nat.le_trans bound (by decide : 8 ≤ 16))
  have next : Full t.size t.data := retained (b:=b) bound all run
  have ready : (tracking.record .uint16 b).length = some 4 := by
    rw [measured,show b.size = 8 from rfl]
  refine ⟨h,t,stores,?_,prepared ready .full,DataViews.index_natural (Nat.le_trans bound
    (by decide)),forwarded _ _ _ _ run,rfl,measured _,halfCall _ _,TypedRABSlice.copy tracking full (p.next/2) .uint16 t,?_,?_⟩
  · rw [pre];exact comparison ready (fun j hit => sourceWord all le hit)
  · rw [post]
    exact comparison (fresh_length .uint16 4) (fun j _ => outputWord next le j)
  · intro i outside _
    have excluded : ¬ i < words t.size := Nat.not_lt_of_ge (Nat.le_trans
      (Nat.min_le_right 4 (t.size/2)) outside)
    rw [outputWord next,shown,ite_eq_right excluded]
end JsProof.Test262.TypedRABSpecies
