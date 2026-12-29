import Test262TypedRABExhaustedRead
import Test262TypedSearchKey
import Test262TypedArrayWriteSet

/-!
The initialization operands are contiguous ascending numeric keys.
Check key validity and use real Int8 bytes, with a proof against the
shared integer-indexed [[Set]]. A failed conversion never supplies a
default cell. No out-of-range initializer is admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABExhausted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open Resizable (Block Resize resized)
open DataViews (zeros)
open IteratorResize (Region owner iterator layout heap request)
open IteratorIndexed (Level)
open TypedRABLength (Shape)
open KeyedTable.Read (take word datum Reader)
open IteratorResize.Read (nat)

open TypedArrayWrite (Layout State setIndexed encode)
open Assign (indexKey)

def Program.block (p : Program) : Block := ⟨p.start,p.maximum,zeros⟩

def Program.view (p : Program) (le : Bool) : TypedArrayWrite.Layout :=
  ⟨owner,p.region.view .int8,le⟩

def openBlock {S : Type} (b : Block) (h : Heap S) : TypedArrayWrite.State S :=
  ⟨.live b.size,b.data,h⟩

def write (p : Program) (le : Bool) (i v : Nat) (b : Block) : Option Block := do
  guard (decide (i < 10))
  let n ← (p.region.record .int8 b).length
  guard (decide (i < n))
  let (word,_) ← encode (p.view le) (.number (.ofNat v))
  let a := TypedArrayIndex.Snapshot.mk (p.region.record .int8 b) le b.data
  return {b with data := (a.span i).write word b.data}

def Wrote (p : Program) (le : Bool) (i v : Nat) (b t : Block) : Prop :=
  t.size = b.size ∧ t.maximum = b.maximum ∧
  ∀ {S : Type} (hook : TypedArrayWrite.Primitive S) call h,
    setIndexed hook call (p.view le) (openBlock b h) (indexKey i)
      (Indexed.number v) (.object owner) = some (.normal true,openBlock t h)

variable {p : Program} {le : Bool} {i v : Nat} {b t : Block}

theorem wrote (ok : write p le i v b = some t) : Wrote p le i v b t := by
  obtain ⟨_,small,rest⟩ := unpack ok
  obtain ⟨n,size,rest⟩ := unpack rest
  obtain ⟨_,valid,rest⟩ := unpack rest
  obtain ⟨⟨_,_⟩,encoded,eq⟩ := unpack rest
  cases eq
  have key := TypedSearch.key_proof (of_decide_eq_true (guarded small))
  have hit := key.valid _ n size (of_decide_eq_true (guarded valid))
  refine ⟨rfl,rfl,?_⟩
  intro _ hook call h
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,key.canonical,.same rfl
    (.done (.scalar (d:=.number (.ofNat v)) rfl rfl) (.hit hit encoded))⟩

def seed (p : Program) (le : Bool) : Nat → List Nat → Block → Option Block
  | _,[],b => some b
  | j,x::xs,b => do seed p le (j+1) xs (← write p le j x b)

inductive Initialized (p : Program) (le : Bool) : Nat → List Nat → Block → Block → Prop
  | nil : Initialized p le j [] s s
  | put : Wrote p le j x s u → Initialized p le (j+1) xs u z →
      Initialized p le j (x::xs) s z

theorem initialized {xs} (ok : seed p le i xs b = some t) : Initialized p le i xs b t := by
  induction xs generalizing i b with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := unpack ok
    exact .put (wrote one) (ih rest)

theorem Initialized.size {xs} (run : Initialized p le i xs b t) :
    t.size = b.size ∧ t.maximum = b.maximum := by
  induction run with
  | nil => exact ⟨rfl,rfl⟩
  | put w _ ih => exact ⟨ih.1.trans w.1,ih.2.trans w.2.1⟩
end JsProof.Test262.TypedRABExhausted
