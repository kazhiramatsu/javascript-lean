import Test262TemporalDisplayUnitsReject

/-!
Each phase evaluates a constructor before allocating the function arguments. Evidence for the original binding is retained across the second invocation.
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

def check (p : Program) :=
  supported p.first.family && (site p.first.family).target.admitted &&
    decide (p.first.family = p.second.family ∧ 0 < p.invalid.length ∧
      (p.invalid.map str).length ≤ Arrays.maxLength) &&
    match p.first.evaluate,p.second.evaluate with
    | some v,some other => Table.test v p.one && Table.test other p.two &&
        p.invalid.all (rejects v.family)
    | _,_ => false

structure Checked (p : Program) : Prop where
  listed : (site p.first.family).target.Listed
  family : p.first.family = p.second.family
  positive : 0 < p.invalid.length
  size : (p.invalid.map str).length ≤ Arrays.maxLength
  cases : ∃ v other, p.first.evaluate = some v ∧ p.second.evaluate = some other ∧
    Table.test v p.one = true ∧ Table.test other p.two = true ∧ p.invalid.all (rejects v.family) = true

theorem checked (ok : check p = true) : Checked p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,listed⟩,eq,pos,size⟩,tables⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,eq,pos,size,?_⟩
  split at tables
  · rw [Bool.and_eq_true,Bool.and_eq_true] at tables
    exact ⟨_,_,by assumption,by assumption,tables.1.1,tables.1.2,tables.2⟩
  · cases tables

def Phase (strict : Bool) (r : Realm) (fn : ObjectId) (input : Input) (table : Table)
    (v : Payload) (i : ObjectId) (w z : World S) :=
  ∃ t, Built strict r input v i w t ∧ CheckedTable strict r fn v i table t z

theorem phase {input : Input} (strict : Bool) (live : Live r (site input.family) w)
    (clean : Pristine r fn w) (ok : input.evaluate = some v) (rows : Table.test v table = true) :
    ∃ i z, Phase strict r fn input table v i w z ∧ Context r fn v i z ∧ w.extendsHeap z := by
  obtain ⟨i,t,made⟩ := build strict live ok
  have current := live.preserved made.ext
  rw [← made.values.2.2.1] at current
  have start := Context.mk current (clean.more made.ext) made.saved
  obtain ⟨z,visited,tz⟩ := testTable strict start rows
  exact ⟨i,z,⟨t,made,visited⟩,start.keep tz,World.append made.ext tz⟩

end JsProof.Test262.TemporalDisplayUnits
