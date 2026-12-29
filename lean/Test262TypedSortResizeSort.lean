import Test262TypedSortResizeGate
import Test262TypedSortResizeCells

/-!
Read-through-holes collection, a pure stable sort over all permitted
comparison schedules and the Set loop on the same live typed-array
receiver. Invalidated views stop before the first read or comparison.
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
open TypedArrays.NatSort (Sorted sort)
open TypedRABBatch (validate)

def invoke (c : Context) (r : Region) (s : Buffer) (how : Order) (caught : Bool) :
    Option Buffer := do
  guard (how.enabled c)
  match r.length s.size with
  | none => guard caught; return s
  | some n =>
    guard (!caught)
    let xs := column r s 0 n
    guard (xs.all (fun x => decide (x < 11)))
    writes r s 0 (sort how.grade xs)

inductive Finish (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (how : Order) : Bool → Buffer → Block → Prop where
  | invalid : validate r e b = .typeError → Finish r s e le b how true s b
  | normal : validate r e b = .normal (r.record e b) →
      (r.record e b).length = some xs.length →
      Reads r s e le b 0 xs →
      Sorted (format e).big how.grade xs ys (how.cmp (format e).big) →
      Writes r e le 0 ys s b t d → Finish r s e le b how false t d

structure Invoked (c : Context) (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (how : Order) (caught : Bool) (t : Buffer) (d : Block) : Prop where
  declared : how.enabled c = true
  method : Selected e r b how
  result : Finish r s e le b how caught t d

theorem invoked {c r s t e le b how caught} (image : Image e le s b)
    (ok : invoke c r s how caught = some t) :
    ∃ d, Invoked c r s e le b how caught t d ∧ Image e le t d := by
  obtain ⟨_,passed,ok⟩ := unpack ok
  cases len : r.length s.size with
  | none =>
    rw [len] at ok
    obtain ⟨_,yes,done⟩ := unpack ok
    cases done
    rw [guarded yes]
    exact ⟨b,⟨guarded passed,selected ..,.invalid (TypedRABBatch.rejected image len)⟩,image⟩
  | some n =>
    rw [len] at ok
    obtain ⟨_,no,ok⟩ := unpack ok
    obtain ⟨_,all,ok⟩ := unpack ok
    obtain ⟨d,done,after⟩ := put image ok
    obtain ⟨valid,length⟩ := TypedRABBatch.validated image len
    have enough : 0+n ≤ cells r s := by rw [cells,len,Nat.zero_add];exact Nat.le_refl _
    have small := guarded all
    rw [Values.checked_all] at small
    have clear : caught = false := by cases caught <;> first | rfl | cases no
    rw [clear]
    refine ⟨d,⟨guarded passed,selected ..,.normal valid ?_ (read image enough)
      (sorted (fun x hx => of_decide_eq_true (small x hx)) _ _) done⟩,after⟩
    rw [column_length];exact length
end JsProof.Test262.TypedSortResize
