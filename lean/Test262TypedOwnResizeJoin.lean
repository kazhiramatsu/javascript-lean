import ObjectTypedOwnReflect
import ObjectArrayJoin
import Test262TypedJoinGrowthMemory

/-!
Render each finite projection by a dense JS array and Array.prototype.join.
The heap is fresh. Neither the boolean nor the string cases can call user code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Keys (plan emit)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open IteratorResize (Region)
open Resizable (Block)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat)
open Assignments (ascii)

namespace Projection

def hasKeys (n : Nat) := [0,1,2,3,4].map fun i => flag (decide (i < n))

def props (n : Nat) := (emit 0 n []).map TypedArrays.Keys.value

def items (has : Bool) (n : Nat) := if has then hasKeys n else props n

def array (xs : List V) := Arrays.build (some 1) xs.length (xs.map some)

def world (xs : List V) : Heap Unit := ⟨[array xs,{}],()⟩

def ops : ArrayJoin.Ops Unit where
  base := {
    box := fun _ _ => none
    get := fun h i k => Objects.get (fun _ _ _ t => (.typeError,t)) h i k (.object i) 1
    has := fun _ _ _ => none
    convert := fun h v => match v with
      | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
      | _ => none }
  text := fun h v => match v with
    | .primitive (.flag b) => some (.normal (ascii (if b then "true" else "false")),h)
    | .primitive (.text s) => some (.normal s,h)
    | _ => none

def comma : V := .primitive (.text [44])

def Joined (xs : List V) (s : Text) :=
  ArrayJoin.Executes ops (world xs) (.object 0) comma (.normal s,world xs) xs.length

def textOf : V → Text
  | .primitive (.flag b) => ascii (if b then "true" else "false")
  | .primitive (.text s) => s
  | _ => []

def output (has : Bool) (n : Nat) :=
  ArrayJoin.render [44] 0 [] ((items has n).map textOf)

theorem finite {P : Nat → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) {n : Nat} (small : n ≤ 5) : P n := by
  match n with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f
  | n+6 => exact False.elim ((Nat.not_succ_le_self 5) (Nat.le_trans (Nat.le_add_left 6 n) small))

private theorem computed {xs : List V} {s : Text}
    (eq : ArrayJoin.invoke ops (world xs) (.object 0) comma xs.length =
      some (.normal s,world xs))
    (prep : ArrayJoin.prepare ops (world xs) (.object 0) comma =
      some (.normal ⟨0,xs.length,[44]⟩,world xs)) : Joined xs s := by
  obtain ⟨n,run,_⟩ := ArrayJoin.invoke_iff.mp eq
  obtain ⟨p,h,_,pre,_,_,len,_⟩ := ArrayJoin.normal_result run
  cases Option.some.inj (pre.symm.trans prep)
  rw [len] at run
  exact run

set_option exponentiation.threshold 2200 in
theorem joins (has : Bool) {n : Nat} (small : n ≤ 5) :
    Joined (items has n) (output has n) := by
  refine finite (P:=fun i => Joined (items has i) (output has i)) ?_ ?_ ?_ ?_ ?_ ?_ small
  all_goals cases has <;> exact computed rfl rfl

end Projection
end JsProof.Test262.TypedOwnResize
