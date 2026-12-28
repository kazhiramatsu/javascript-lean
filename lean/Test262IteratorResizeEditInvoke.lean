import Test262IteratorResizeEditActions

/-!
Snapshot the current view length, convert the small scalar arguments
and invoke the ordinary Array range planner. The fixture's fill helper
converts Number to BigInt only when required by the receiver kind.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


inductive Job where
  | reverse
  | copy (target first : Nat) (last : Option Nat)
  | fill (value : Nat) (args : Option (Nat × Nat))
  deriving Repr, Lean.ToExpr, DecidableEq

def Job.request (big : Bool) : Job → ArrayRange.Request
  | .reverse => ⟨.reverse,.object owner,[]⟩
  | .copy i j none => ⟨.copyWithin,.object owner,[num i,num j]⟩
  | .copy i j (some k) => ⟨.copyWithin,.object owner,[num i,num j,num k]⟩
  | .fill v none => ⟨.fill,.object owner,[emitted big v,.undef,.undef]⟩
  | .fill v (some (i,j)) => ⟨.fill,.object owner,[emitted big v,num i,num j]⟩

def relative (n i : Nat) := ArrayEdit.relative n (ArraySearch.truncate (.ofNat i))

def Job.plan (big : Bool) (n : Nat) : Job → ArrayRange.Plan
  | .reverse => .reverse owner n
  | .copy i j last =>
    .copy owner (ArrayRange.Copy.make n (relative n i) (relative n j)
      ((last.map (relative n)).getD n))
  | .fill v none =>
    let lo := ArrayEdit.relative n (.natural 0)
    .fill owner lo (n-lo) (emitted big v)
  | .fill v (some (i,j)) =>
    .fill owner (relative n i) (relative n j - relative n i) (emitted big v)

def Job.run (r : Region) (s : Buffer) (big : Bool) (job : Job) : Option Buffer := do
  let (.normal (.object result),t) ←
      ArrayRange.invoke (ops r big) (memory s) (job.request big) 8 | none
  guard (decide (result = owner))
  return t.extra

variable {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block}

theorem size (r : Region) (s : Buffer) : cells r s ≤ s.size := by
  unfold cells
  cases hit : r.length s.size with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_trans (Nat.le_add_left ..) (IteratorResize.room hit)

theorem measured (r : Region) (s : Buffer) (big : Bool) :
    ArrayEdit.measure (ops r big).edit (memory s) owner =
      some (.normal (ArraySearch.truncate (.ofNat (cells r s))),memory s) := rfl

theorem prepared (small : s.size ≤ 8) (r : Region) (big : Bool) (job : Job) :
    ArrayRange.prepare (ops r big) (memory s) (job.request big) =
      some (.normal (job.plan big (cells r s)),memory s) := by
  have obj : (job.request big).receiver = .object owner := by
    cases job with
    | reverse => rfl
    | copy _ _ arg => cases arg <;> rfl
    | fill _ arg => cases arg <;> rfl
  have box : ArraySearch.toObject (ops r big).edit.base (memory s) (job.request big).receiver =
      some (.normal owner,memory s) := by rw [obj];rfl
  rw [ArrayRange.captured (r:=job.request big) box (measured r s big),
    ArraySearch.length_nat (Nat.le_trans (size r s) (Nat.le_trans small (by decide)))]
  cases job with
  | reverse => rfl
  | copy _ _ arg => cases arg <;> rfl
  | fill _ arg => cases arg <;> rfl

structure Effect (r : Region) (job : Job) (e : Element) (le : Bool)
    (s : Buffer) (b : Block) (u : Buffer) (last : Block) : Prop where
  source : Image e le s b
  length : cells r s = (r.record e b).length.getD 0
  sequence : ∃ t, t.extra = u ∧
    ArrayRange.Executes (ops r (format e).big) (memory s) (job.request (format e).big)
      (.normal (.object owner),t) (job.plan (format e).big (cells r s)).script.length ∧
    ArrayRange.Steps (ops r (format e).big) (memory s)
      (job.plan (format e).big (cells r s)).script (.normal (),t)
  bytes : Stores r e le s b u last
  result : Image e le u last

theorem effect {job : Job} {u : Buffer} (image : Image e le s b)
    (ok : job.run r s (format e).big = some u) : ∃ last, Effect r job e le s b u last := by
  obtain ⟨⟨reply,t⟩,run,ok⟩ := unpack ok
  cases reply with
  | normal v =>
    cases v with
    | object i =>
      obtain ⟨_,same,done⟩ := unpack ok
      have eq : i = owner := of_decide_eq_true (guarded same)
      subst i
      cases done
      obtain ⟨_,ran,_⟩ := ArrayRange.invoke_iff.mp run
      obtain ⟨p,start,seen,_,writes,work⟩ := ArrayRange.success ran
      rw [prepared image.bound] at seen
      cases seen
      obtain ⟨last,changed,after⟩ := sequence writes e le b rfl image
      refine ⟨last,image,(IteratorResizeCallback.length_read image r).symm,?_,changed,after⟩
      rw [work]
      exact ⟨t,rfl,ran,writes⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.IteratorResizeEdit
