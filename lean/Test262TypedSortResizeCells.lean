import Test262TypedRABBatchWrites
import Test262TypedSortResizeComparator
import Test262IteratorResizeEditCompact

/-!
Read the entire selected window in order, then write back in order.
Each indexed operation is tied to the element codec and the current
byte image. A committed write becomes the next access's input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.NatSort (Grade scalar)
open IteratorResizeCallback (emitted cells concrete projected)
open Resizable (Block)
open IteratorResizeEdit (pack unpackCells transfer Packet)

def full : Region := ⟨0,none⟩

def column (r : Region) (s : Buffer) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s.cell (r.offset+i) :: column r s (i+1) n

def writes (r : Region) (s : Buffer) (i : Nat) : List Nat → Option Buffer
  | [] => some s
  | x::xs => do
    let next ← TypedRABBatch.write r s i x
    writes r next (i+1) xs

inductive Reads (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) :
    Nat → List Nat → Prop where
  | done : Reads r s e le b i []
  | step : TypedRABBatch.ReadAt r s e le b i x →
      Reads r s e le b (i+1) xs → Reads r s e le b i (x::xs)

inductive Writes (r : Region) (e : Element) (le : Bool) :
    Nat → List Nat → Buffer → Block → Buffer → Block → Prop where
  | done : Writes r e le i [] s b s b
  | step : ForOf.Resize.conversion e x = scalar (format e).big x →
      TypedRABBatch.Written r s e le b i x t d →
      Writes r e le (i+1) xs t d z last → Writes r e le i (x::xs) s b z last

variable {s t : Buffer} {r : Region} {e : Element} {le : Bool}
  {b : Block} {i n : Nat} {xs : List Nat}

theorem column_length (r s i n) : (column r s i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [column,List.length_cons,ih]

theorem read (image : Image e le s b) (valid : i+n ≤ cells r s) :
    Reads r s e le b i (column r s i n) := by
  induction n generalizing i with
  | zero => exact .done
  | succ n ih =>
    rw [column]
    have shifted : (i+1)+n ≤ cells r s := by rw [Nat.add_right_comm];exact valid
    exact .step (TypedRABBatch.read image (Nat.le_trans (Nat.le_add_right _ _) shifted)) (ih shifted)

theorem put (image : Image e le s b) (ok : writes r s i xs = some t) :
    ∃ d, Writes r e le i xs s b t d ∧ Image e le t d := by
  induction xs generalizing i s b with
  | nil => cases ok;exact ⟨b,.done,image⟩
  | cons x xs ih =>
    obtain ⟨u,stored,rest⟩ := unpack ok
    obtain ⟨d,w⟩ := TypedRABBatch.written_at image stored
    obtain ⟨_,yes,_⟩ := unpack stored
    obtain ⟨last,tail,after⟩ := ih w.stored rest
    exact ⟨last,.step (TypedRABBatch.exact_input e (of_decide_eq_true (guarded yes)).2) w tail,after⟩
end JsProof.Test262.TypedSortResize
