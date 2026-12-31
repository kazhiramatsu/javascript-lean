import Test262TemporalFactoryDefaultsValue

/-!
Predict only the getters actually reached by each assertion. The helper checks include missing ISO era fields or the default month-day and year-month references. No extra comparison with the original object is required.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryDefaults
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site Live)
open TemporalTypes (Bag Part Atom Clean)
open TemporalDefault (Expect)
open TemporalOverflow (Item Held Backed factoryOK)
open TemporalInlineOptions (Parents)
open Constrain (Form)
open TemporalHelpers (Helper)
variable {S : Type} {w t u z : World S} {f : Family} {i j k func : ObjectId} {v : Payload}
variable {r : Realm} {strict : Bool} {x : Item} {y : V} {b : Bag}

def projections : Expect → List TemporalReplica.Read
  | .helper h xs =>
    let extra := match h with
      | .date | .dateTime | .yearMonth => TemporalReplica.era
      | _ => []
    extra ++ List.zipWith (fun k a => TemporalReplica.read k (TemporalReplica.scalar a))
      (TemporalReplica.keys h) xs
  | .same k a => [TemporalReplica.read k (TemporalReplica.scalar a)]

def permitted (form : Form) := form = .literal ∨ form = .empty ∨ form = .arrow

def defaultRef : Payload → Option Int
  | .monthDay _ => some 1972
  | .yearMonth _ => some 1
  | _ => none

def agrees (v : Payload) (a : Row) :=
  decide (a.form = .literal ∨ a.form = .empty ∨ a.form = .arrow) &&
  TemporalDefault.agrees v a.result && TemporalReplica.checkRef v (defaultRef v) &&
  (projections a.result).all (TemporalReplica.Read.ok v)

def test (f : Family) (rows : List Row) (x : Item) :=
  (value f x).any fun v =>
    decide (v.family = f) && v.valid && rows.all (agrees v)

def check (p : Program) :=
  p.items.all (factoryOK p.input.family) &&
  p.items.all (test p.input.family p.loop) &&
  test p.input.family p.tail (.fields p.bag)

variable {a : Row} {rows : List Row} {p : Program}

structure Assertion (v : Payload) (a : Row) : Prop where
  allowed : permitted a.form
  values : TemporalDefault.Matches v a.result
  reference : TemporalReplica.Reference v (defaultRef v)
  fields : (projections a.result).all (TemporalReplica.Read.ok v) = true

theorem assertion (ok : agrees v a = true) : Assertion v a := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,TemporalDefault.matched ok.1.1.2,TemporalReplica.reference ok.1.2,ok.2⟩

structure Checked (f : Family) (rows : List Row) (x : Item) (v : Payload) : Prop where
  actual : ValueOf f x v
  family : v.family = f
  valid : v.valid = true
  tests : rows.all (agrees v) = true

theorem checked (ok : test f rows x = true) : ∃ v, Checked f rows x v := by
  unfold test at ok
  cases hit : value f x <;> rw [hit] at ok
  · cases ok
  · obtain ⟨good,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨fam,valid⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨_,computes hit,of_decide_eq_true fam,valid,all⟩

end JsProof.Test262.TemporalFactoryDefaults
