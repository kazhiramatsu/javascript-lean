import Test262DateInvalidLimitTerms
import ObjectArrayCreate
import NumberOrder

/-! An immutable dense literal is allocated before the loop. The length
is read once. The index is read on each fresh Date heap, after resolving
its inherited setTime method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidLimit
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateInvalidISO (Active Clock Invalidated Observed realm initial ready allowed)
set_option exponentiation.threshold 4096

def slots (ns : List Number) := ns.map (fun n => some (ClipWrite.arg n))
def table (ns : List Number) := Arrays.build (some realm.arrayProto) ns.length (slots ns)
def start (ns : List Number) := initial.push (table ns) none
def arrayId := initial.heap.nodes.length

structure Present (ns : List Number) (w : World Unit) : Prop where
  node : w.heap.node arrayId = some (table ns)
  small : ns.length ≤ Arrays.maxLength

structure Initialized (ns : List Number) : Prop where
  literal : Arrays.literal (some realm.arrayProto) (slots ns) = some (table ns)
  fresh : initial.heap.node arrayId = none
  array : Present ns (start ns)
  length : IntrinsicOwn.Reads (start ns).heap arrayId Assign.lengthKey (ClipWrite.arg (.ofNat ns.length))
  active : Active (start ns)

variable {ns tail : List Number} {w t : World Unit} {i : Nat} {x : Number}

theorem initialized (small : ns.length ≤ Arrays.maxLength) : Initialized ns := by
  obtain ⟨fresh,node,_,ex⟩ := initial.pushed (table ns) none
  have len : (table ns).own Assign.lengthKey =
      some (.data (ClipWrite.arg (.ofNat ns.length)) true false false) := rfl
  refine ⟨?_,fresh,⟨node,small⟩,IntrinsicOwn.HasSlot.read ⟨_,node,len⟩,ready.keep ex⟩
  unfold Arrays.literal slots table
  rw [List.length_map,ite_eq_left small]
  rfl

theorem Present.keep (p : Present ns w) (ex : w.extendsHeap t) : Present ns t :=
  ⟨(ex.2 _ _ p.node).1,p.small⟩

structure Cursor (ns : List Number) (i : Nat) (tail : List Number) : Prop where
  length : i + tail.length = ns.length
  values : ∀ k, Arrays.slot (slots ns) (i+k) = Arrays.slot (slots tail) k

theorem beginCursor (ns : List Number) : Cursor ns 0 ns :=
  ⟨Nat.zero_add _,fun k => by rw [Nat.zero_add]⟩

theorem Cursor.next (c : Cursor ns i (x::tail)) : Cursor ns (i+1) tail := by
  refine ⟨?_,fun k => ?_⟩
  · rw [Nat.succ_add,← Nat.add_succ]
    exact c.length
  · rw [Nat.succ_add,← Nat.add_succ,c.values]
    rfl

theorem Cursor.inside (c : Cursor ns i (x::tail)) : i < ns.length :=
  c.next.length ▸ Nat.le_add_right (i+1) tail.length

theorem Cursor.element (c : Cursor ns i (x::tail)) (p : Present ns w) :
    IntrinsicOwn.Reads w.heap arrayId (Assign.indexKey i) (ClipWrite.arg x) := by
  have size : (slots ns).length ≤ Arrays.maxLength := by
    rw [slots,List.length_map]
    exact p.small
  have hit : Arrays.slot (slots ns) i = some (ClipWrite.arg x) := c.values 0
  have own : (table ns).own (Assign.indexKey i) = some (Descriptor.fresh (ClipWrite.arg x)) := by
    rw [table,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le c.inside p.small),hit]
    rfl
  exact IntrinsicOwn.HasSlot.read ⟨_,p.node,own⟩

def Increment (i : Nat) :=
  (Number.ofNat i).finiteUnits = some (false,i*2^1074) ∧
  (Number.ofNat 1).finiteUnits = some (false,2^1074) ∧
  (Number.ofNat (i+1)).finiteUnits = some (false,i*2^1074 + 2^1074)

theorem Cursor.guard (c : Cursor ns i (x::tail)) (p : Present ns w) :
    (Number.ofNat i).lt (.ofNat ns.length) = true ∧ Increment i := by
  have small : ns.length ≤ 2^53 := Nat.le_trans p.small (by decide)
  have step : i+1 ≤ 2^53 := Nat.le_trans c.inside small
  have prev := Nat.le_trans (Nat.le_succ i) step
  refine ⟨(Number.natural_lt prev small).trans (decide_eq_true c.inside),
    Number.natural_exact prev,rfl,?_⟩
  rw [Number.natural_exact step,Nat.succ_mul]

end JsProof.Test262.DateInvalidLimit
