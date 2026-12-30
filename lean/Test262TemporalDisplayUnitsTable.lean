import Test262TemporalDisplayUnitsWalk

/-!
The function receives an already constructed table. The remaining forEach uses a different callback and must fail at a witnessed option-read or validation step. An unknown step cannot qualify.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayUnits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Bag Pristine)
open TemporalStringPrecision (Query Saved Observed Bound bound site settings)
open Objects.Temporal.Options (Field Measure)
open Objects.Temporal.StringPrecision (Setting printValue displayDuration Printed)
open TemporalDisplayPlural (Built build supported str compute query answer)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family} {u : Measure}
variable {cfg : Setting}
variable {S : Type} {r : Realm} {fn i j k m n off a : ObjectId} {w t z h : World S}
variable {strict : Bool} {row : Row} {table : Table} {rows : List Row} {p : Program}
variable {vs : List V} {val : V} {b : World S}

def CheckedTable (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (table : Table) (w z : World S) :=
  ∃ vs t a h, Rows r w table.rows vs t ∧ TemporalTypes.Literal r t vs a h ∧
    vs.length = table.rows.length ∧ Staged h table.rows vs ∧
    Walk strict r fn v i a vs.length h 0 table.rows z ∧
    Available z a vs.length 0 vs ∧ Staged z table.rows vs

theorem testTable (strict : Bool) (ctx : Context r fn v i w)
    (ok : Table.test v table = true) :
    ∃ z, CheckedTable strict r fn v i table w z ∧ w.extendsHeap z := by
  rw [Table.test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨vs,t,rows,ready,size,wt⟩ := createTable r w table.rows
  have small : vs.length ≤ Arrays.maxLength := by rw [size]; exact ok.1.2
  obtain ⟨a,h,outer,live,th⟩ := TemporalTypes.literal r t small
  have wh := World.append wt th
  obtain ⟨z,visited,hz⟩ := walk strict (ctx.keep wh) (ready.keep th) live ok.2
  exact ⟨z,⟨vs,t,a,h,rows,outer,size,ready.keep th,visited,live.later hz,
    ready.keep (World.append th hz)⟩,World.append wh hz⟩

def request : TemporalOptions.Request := ⟨.smallestUnit,.shorthand⟩

def rejects (f : Family) (x : Text) :=
  (Options.readOrder .display f).any fun order =>
    (Options.errorAt .display (request.lookup x) order).isSome

theorem firstError (ok : rejects f x = true) :
    ∃ order err, Options.readOrder .display f = some order ∧
      Options.First .display (request.lookup x) order err := by
  unfold rejects at ok
  cases plan : Options.readOrder .display f with
  | none => rw [plan] at ok; cases ok
  | some order =>
    rw [plan] at ok
    change (Options.errorAt .display (request.lookup x) order).isSome = true at ok
    cases hit : Options.errorAt .display (request.lookup x) order with
    | none => rw [hit] at ok; cases ok
    | some err => exact ⟨order,err,rfl,Options.first_error.mp hit⟩

end JsProof.Test262.TemporalDisplayUnits
