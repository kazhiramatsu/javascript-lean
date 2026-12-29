import Test262TypedRABSliceBytes

/-!
Writing 255 through Uint8Array and reading through Uint16Array.
Both byte orders give 65535 on every fully covered two-byte lane.
No conversion is claimed for a partial trailing byte.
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

open ForOf.Resize (conversion scalar)

def writer (n : Nat) : Fixed := ⟨1,0,.uint8,n⟩

inductive Filled (le : Bool) (n : Nat) : Nat → Bytes → Prop where
  | empty : Filled le n 0 zeros
  | next : Filled le n i h →
    SetRead (writer n) (format .uint8) le i (conversion .uint8 255)
      (.primitive (scalar .uint8 255)) h k →
    Filled le n (i+1) k

def Full (n : Nat) (h : Bytes) := ∀ i, i < n → h 0 i = 255

set_option exponentiation.threshold 4096 in
theorem encoded :
    (format .uint8).encode (conversion .uint8 255) = some (255,false) := by kernel_rfl

set_option exponentiation.threshold 4096 in
theorem decoded :
    (format .uint8).decode 255 = .primitive (scalar .uint8 255) := by kernel_rfl

theorem one (le : Bool) : DataViews.octet le 1 255 0 = 255 := by
  cases le <;> kernel_rfl

theorem filled {n m : Nat} (le : Bool) (small : m ≤ n) :
    ∃ bytes, Filled le n m bytes ∧ Full m bytes := by
  induction m with
  | zero => exact ⟨_,.empty,fun i h => False.elim ((Nat.not_lt_zero i) h)⟩
  | succ i ih =>
    obtain ⟨h,ready,full⟩ := ih (Nat.le_of_succ_le small)
    obtain ⟨k,run⟩ := (writer n).setRead le (TypedArrayResize.codec .uint8).1
      (i:=i) small encoded decoded h
    refine ⟨k,.next ready run,?_⟩
    obtain ⟨word,nan,actual,store,_⟩ := run.effect
    rw [encoded] at actual
    cases actual
    have origin : ((writer n).span le i).start = i := Nat.mul_one _
    intro j inside
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inside) with
    | inl low =>
      rw [store.outside 0 j (.inr (.inl (by rw [origin];exact low)))]
      exact full j low
    | inr eq =>
      subst j
      have top := store.inside 0 (show 0 < 1 by decide)
      rw [origin,Nat.add_zero] at top
      exact top.trans (one le)

theorem retained {b t : Block} {n : Nat} (smaller : n ≤ b.size)
    (full : Full b.size b.data) (run : Resize 0 b n true (true,t)) : Full n t.data := by
  intro i low
  rw [run.copied.2.2.2.2.1 i (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le low smaller,low⟩)]
  exact full i (Nat.lt_of_lt_of_le low smaller)

theorem both {n j : Nat} {h : Bytes} (full : Full n h) (fit : j+2 ≤ n) (le : Bool) :
    pack (h 0) le j 2 = 65535 := by
  have all : pack (h 0) le j 2 = pack (fun _ => 255) le j 2 := by
    apply pack_congr
    exact fun k low => full _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left low _) fit)
  rw [all]
  change pack (fun _ => 255) le 0 2 = 65535
  cases le <;> kernel_rfl

set_option exponentiation.threshold 4096 in
theorem unsigned :
    (format .uint16).decode 65535 = .primitive (.number (.ofNat 65535)) := by kernel_rfl
end JsProof.Test262.TypedRABSpecies
