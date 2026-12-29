import Test262TypedSetSameResizeColumn
import ObjectTypedTransferIdentity

/-!
After each resize, refresh both typed witnesses independently.
Prove the complete .set control flow, the byte-copy result and each
indexed read used by compareArray. Failure of a resize still proceeds
to the call, but the expected list stays unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)

def target (e : Element) := record 2 e
def source (e : Element) := record 1 e

def result (e : Element) (b : Block) : Block :=
  {b with data:=rawCopy (source e b) (target e b) 0 b.data}

def call (e : Element) (b : Block) :=
  let a := source e b
  let d := target e b
  Runs (remote a d .undef) (rawOps (slots a d) (load a d))
    ⟨[],b.data⟩ .start ⟨.result,.normal,⟨[],(result e b).data⟩⟩

structure CopiedBack (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column) : Prop where
  receivers : Pair (source e b) (target e b) xs.length xs.length
  normal : call e b
  copy : Copied (source e b) (target e b) 0 xs.length xs.length b.data (result e b).data
  stable : ∀ block byte, (result e b).data block byte = b.data block byte
  next : Image e le m (result e b) xs
  length : (target e (result e b)).length = some xs.length
  read : Indexed (target e (result e b)) le (result e b).data xs

variable {e : Element} {le success : Bool} {m n : Nat} {b c : Block} {xs : Column}

theorem copied (ok : Image e le m b xs) (small : xs.length ≤ 10) :
    CopiedBack e le m b xs := by
  have views : Pair (source e b) (target e b) xs.length xs.length :=
    TypedSetCopy.pair (a:=source e b) (b:=target e b) (show (1:Nat) ≠ 2 by decide)
      (fun _ => rfl) (ok.count _) (ok.count _)
  have fit : 0+xs.length ≤ xs.length := by rw [Nat.zero_add];exact Nat.le_refl _
  have both := TypedArrays.Transfer.raw_run (offset:=.undef) (d:=.nan)
    views.source views.target rfl fit rfl rfl ⟨[],b.data⟩
  have here : TypedArrays.Transfer.position (target e b).view 0 =
      TypedArrays.Transfer.origin (source e b).view := by
    simp only [TypedArrays.Transfer.position,TypedArrays.Transfer.origin,
      source,target,record,view,Nat.zero_mul,Nat.add_zero]
  have same : ∀ block byte, (result e b).data block byte = b.data block byte :=
    both.2.identity here
  have next : Image e le m (result e b) xs := by
    refine ⟨ok.size,ok.limit,fun i x hit => Eq.trans ?_ (ok.values i x hit)⟩
    unfold ForOf.Resize.load DataViews.Span.read
    apply congrArg
    apply DataViews.pack_congr
    exact fun _ _ => same _ _
  exact ⟨views,both.1,both.2,same,next,next.count _,
    TypedSpan.indexed (next.count _) small (next.contents _)⟩

structure Round (e : Element) (le : Bool) (m : Nat) (b : Block) (xs : Column)
    (n : Nat) (success : Bool) (c : Block) : Prop where
  resizedBlock : Resize 0 b (n*e.bytes) success (success,c)
  transfer : CopiedBack e le m c (resized e xs n success)

theorem bounded (old : xs.length ≤ 10) (next : n ≤ 10) (e : Element) (success : Bool) :
    (resized e xs n success).length ≤ 10 := by
  cases success
  · exact old
  · rw [resized,ite_eq_left rfl,fit_length]
    exact next

theorem round (ok : Image e le m b xs) (bound : m ≤ 10) (size : xs.length ≤ 10)
    (inside : n ≤ m) (success : Bool) : ∃ c, Round e le m b xs n success c := by
  obtain ⟨c,step,changed⟩ := ok.attempt inside success
  exact ⟨c,step,copied changed (bounded size (Nat.le_trans inside bound) _ _)⟩
end JsProof.Test262.TypedSetSameResize
