import Test262ArraySparseExitRealm

/-!
The original preparation stage determines the plan. At most five visits
are attempted. A successful check requires a committed throw, with
a proof for the entire (unbudgeted) edit or range schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparseExit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises same finish)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArrayReserve (Size)
open ArraySearch (truncate toLength limit)

abbrev Edit := ArrayEdit.Ops State
abbrev Error := V × Memory
def visits := 5

def flip (i : Nat) : ArrayRange.Request :=
  ⟨.reverse,.object i,[]⟩

def prepend (i : Nat) : ArrayUpdate.Request :=
  ⟨.ends .unshift,.object i,[.primitive .null]⟩

def reverseRun (edit : Edit) (h : Memory) (i : Nat) : Option Error := do
  let (.normal (.reverse j n),t) ← ArrayRange.prepare (ops edit) h (flip i) | none
  let k := Nat.min visits (n/2)
  let (.throwValue e,u) ← ArrayRange.perform (ops edit) t (Objects.ArraySparseExit.lower j n k)
    | none
  return (e,u)

def unshiftRun (edit : Edit) (h : Memory) (i : Nat) : Option Error := do
  let (.normal (.ends p),t) ← ArrayUpdate.prepare edit h (prepend i) | none
  let n := p.edit.size
  guard (decide (p = ArrayEnds.insert i n 0 [.primitive .null]))
  let ⟨.throwValue e,u,_⟩ ← ArrayEdit.perform edit t
    (Objects.ArraySparseExit.upper i n (Nat.min visits n)) | none
  return (e,u)

def run (edit : Edit) (h : Memory) (i : Nat) : Method → Option Error
  | .flip => reverseRun edit h i
  | .prepend => unshiftRun edit h i

def Executed (edit : Edit) (h : Memory) (i : Nat) (e : V) (u : Memory) : Method → Prop
  | .flip => ∃ w, ArrayRange.Executes (ops edit) h (flip i) (.throwValue e,u) w
  | .prepend => ∃ w, ArrayUpdate.Executes edit h (prepend i) (.throwValue e,u) w

variable {edit : Edit} {h u : Memory} {i : Nat} {e : V}

theorem reversed (ok : reverseRun edit h i = some (e,u)) : Executed edit h i e u .flip := by
  obtain ⟨⟨result,t⟩,prepare,rest⟩ := unpack ok
  cases result with
  | normal p =>
    cases p with
    | reverse j n =>
      obtain ⟨⟨status,x⟩,steps,eq⟩ := unpack rest
      cases status with
      | throwValue =>
        cases eq
        exact Objects.ArraySparseExit.reverse prepare (Nat.min_le_right visits _) steps
      | _ => cases eq
    | _ => cases rest
  | _ => cases rest

theorem prepended (ok : unshiftRun edit h i = some (e,u)) :
    Executed edit h i e u .prepend := by
  obtain ⟨⟨result,t⟩,prepare,rest⟩ := unpack ok
  cases result with
  | normal p =>
    cases p with
    | ends p =>
      obtain ⟨_,test,rest⟩ := unpack rest
      obtain ⟨⟨status,x,seen⟩,steps,eq⟩ := unpack rest
      cases status with
      | throwValue =>
        cases eq
        have same := of_decide_eq_true (guarded test)
        rw [same] at prepare
        exact Objects.ArraySparseExit.unshift prepare (Nat.min_le_right visits _) steps
      | _ => cases eq
    | _ => cases rest
  | _ => cases rest

theorem executed {m : Method} (ok : run edit h i m = some (e,u)) : Executed edit h i e u m := by
  cases m with
  | flip => exact reversed ok
  | prepend => exact prepended ok

end JsProof.Test262.ArraySparseExit
