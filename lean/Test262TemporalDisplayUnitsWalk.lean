import Test262TemporalDisplayUnitsStage

/-!
Read length and index for each for-of step, including the terminating read. Destructure the actual row, call toString on the argument receiver and compare the resulting primitive string with the second entry.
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

structure Context (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId) (w : World S) : Prop where
  live : Live r (site v.family) w
  clean : Pristine r fn w
  saved : Saved r w v i

theorem Context.keep (c : Context r fn v i w) (ext : w.extendsHeap t) : Context r fn v i t :=
  ⟨c.live.preserved ext,c.clean.more ext,c.saved.keep ext⟩

def Unpack (strict : Bool) (w : World S) (val : V) (row : Row) :=
  ∃ j, val = .object j ∧ Reads w.heap j lengthKey (.primitive (.number (.ofNat 2))) ∧
    Reads w.heap j (indexKey 0) (str row.unit) ∧ Bound strict "smallestUnit" (str row.unit) ∧
    Reads w.heap j (indexKey 1) (str row.expected) ∧ Bound strict "expectedResult" (str row.expected)

theorem unpack (strict : Bool) (ready : Visible w row val) : Unpack strict w val row := by
  obtain ⟨j,same,fields⟩ := ready
  obtain ⟨len,read⟩ := fields.2 _ (World.unchanged _)
  exact ⟨j,same,len,read 0 _ rfl,bound _ _ _,read 1 _ rfl,bound _ _ _⟩

inductive Walk (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i a n : ObjectId) :
    World S → Nat → List Row → World S → Prop where
  | done {w : World S} : Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Walk strict r fn v i a n w n [] w
  | next {w t z : World S} {k j : Nat} {row : Row} {rows : List Row} {val : V} :
      Reads w.heap a lengthKey (.primitive (.number (.ofNat n))) → k < n →
      Reads w.heap a (indexKey k) val → Unpack strict w val row →
      Observed strict r fn v i w (query "expectedResult" row.unit row.expected) j t →
      (∀ s, compute v row.unit = some s → Identity.same (str s) (str row.expected) = true) →
      Walk strict r fn v i a n t (k+1) rows z → Walk strict r fn v i a n w k (row::rows) z

theorem walk (strict : Bool) (ctx : Context r fn v i w) (staged : Staged w rows vs)
    (data : Available w a n off vs) (ok : rows.all (Row.test v) = true) :
    ∃ t, Walk strict r fn v i a n w off rows t ∧ w.extendsHeap t := by
  induction rows generalizing vs w off with
  | nil =>
    cases staged
    have same : off = n := data.1
    rw [same]
    exact ⟨_,.done (data.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row rows ih =>
    cases staged with
    | @next _ val _ vs head rest =>
      obtain ⟨len,read⟩ := data.2 _ (World.unchanged _)
      have lt : off < n := by
        have size : off + (vs.length + 1) = n := data.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨computed,yes⟩ := Row.correct ok.1
      obtain ⟨j,t,seen,ext⟩ := TemporalStringPrecision.call strict ctx.live ctx.clean ctx.saved yes
      obtain ⟨z,tail,later⟩ := ih (ctx.keep ext) (rest.keep ext) (data.next ext) ok.2
      refine ⟨_,.next len lt (read 0 _ rfl) (unpack strict head) seen ?_ tail,World.append ext later⟩
      intro s eq
      rw [Option.some.inj (eq.symm.trans computed)]
      exact (Identity.same_iff _ _).mpr rfl

end JsProof.Test262.TemporalDisplayUnits
