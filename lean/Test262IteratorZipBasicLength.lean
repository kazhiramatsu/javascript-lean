import Test262IteratorZipBasicProbe
import Test262Reflexivity

/-!
Where a packed row is checked, verifyProperty tests length by
growing it one slot and restoring it before checking any element.
The restored object must be identical and deletion must be refused.
These checks use ArraySetLength with the real array descriptors.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
open IteratorZipRows (Memory)
open Arrays (changeSize)

def LengthOK (o : Object) (n : Nat) : Prop :=
  o.own lengthKey = some (Arrays.lengthDesc n true) ∧
    ∃ t, changeSize o n true {} (n+1) = (true,t) ∧
      t.own lengthKey = some (Arrays.lengthDesc (n+1) true) ∧
      changeSize t (n+1) true {} n = (true,o)

theorem restored_length {o n} (ok : LengthOK o n) {h : Memory} {i}
    (node : h.node i = some o) :
    Deletion.Removed h i lengthKey (.normal false,h) ∧
    ∃ t, changeSize o n true {} (n+1) = (true,t) ∧
      t.own lengthKey = some (Arrays.lengthDesc (n+1) true) ∧
      changeSize t (n+1) true {} n = (true,o) :=
  ⟨.locked node ok.1 rfl,ok.2⟩

def packed (vs : List V) := Arrays.build (some arrayProto) vs.length (vs.map some)

def raised (vs : List V) := Arrays.build (some arrayProto) (vs.length+1) (vs.map some)

private theorem up1 :
    (fun (a : V) => changeSize (packed [a]) 1 true {} 2) =
    (fun (a : V) => (true,raised [a])) := by kernel_rfl

private theorem down1 :
    (fun (a : V) => changeSize (raised [a]) 2 true {} 1) =
    (fun (a : V) => (true,packed [a])) := by kernel_rfl

private theorem up2 :
    (fun (a b : V) => changeSize (packed [a,b]) 2 true {} 3) =
    (fun (a b : V) => (true,raised [a,b])) := by kernel_rfl

private theorem down2 :
    (fun (a b : V) => changeSize (raised [a,b]) 3 true {} 2) =
    (fun (a b : V) => (true,packed [a,b])) := by kernel_rfl

private theorem up3 :
    (fun (a b c : V) => changeSize (packed [a,b,c]) 3 true {} 4) =
    (fun (a b c : V) => (true,raised [a,b,c])) := by kernel_rfl

private theorem down3 :
    (fun (a b c : V) => changeSize (raised [a,b,c]) 4 true {} 3) =
    (fun (a b c : V) => (true,packed [a,b,c])) := by kernel_rfl

theorem packed_length {vs : List V} (small : vs.length ≤ 3) :
    LengthOK (packed vs) vs.length := by
  cases vs with
  | nil => exact ⟨rfl,raised [],by kernel_rfl,rfl,by kernel_rfl⟩
  | cons a vs =>
    cases vs with
    | nil => exact ⟨rfl,raised [a],(congrFun up1 a),rfl,
          (congrFun down1 a)⟩
    | cons b vs =>
      cases vs with
      | nil => exact ⟨rfl,raised [a,b],(congrFun (congrFun up2 a) b),rfl,
          (congrFun (congrFun down2 a) b)⟩
      | cons c vs =>
        cases vs with
        | nil => exact ⟨rfl,raised [a,b,c],(congrFun (congrFun (congrFun up3 a) b) c),rfl,
          (congrFun (congrFun (congrFun down3 a) b) c)⟩
        | cons => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
              (Nat.succ_le_succ (Nat.zero_le _))))) small))

end JsProof.Test262.IteratorZipBasic
