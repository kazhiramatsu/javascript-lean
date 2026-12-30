import Test262TemporalLunarDeltaModel

/-!
NonISODateAdd uses the explicitly signed input, while Difference
independently balances the two endpoints in the largest unit from
the current property key. The recovered amount must match all fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)

variable {p : Params} {back : Bool} {r : Row} {a b : DateValue}

structure Calculation (p : Params) (back : Bool) (r : Row) (a b : DateValue) : Prop where
  duration : r.amount.allowed p.kind = true
  fromDate : createDate p.system p.kind r.start = some a
  input : (payload p.kind a).valid = true
  adjusted : Shift.Applied p.system p.kind a (r.amount.orient back) false false (.normal b)
  output : (payload p.kind b).valid = true
  measured : Difference.Result p.system p.kind back a b r.largest r.amount

theorem calculated (ok : testRow p back r = true) :
    ∃ a b, Calculation p back r a b := by
  unfold testRow at ok
  cases fromDate : Civil.createDate p.system p.kind r.start with
  | none => rw [fromDate] at ok; cases ok
  | some a =>
    rw [fromDate] at ok
    dsimp only at ok
    cases fromAdd : Shift.perform p.system p.kind a (r.amount.orient back) false false with
    | none => rw [fromAdd] at ok; cases ok
    | some v =>
      rw [fromAdd] at ok
      cases v with
      | rangeError => cases ok
      | normal b =>
        dsimp only at ok
        rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
        have start := Shift.opening fromDate
        have add := Shift.applied start fromAdd
        exact ⟨a,b,ok.1.1.1,fromDate,ok.1.1.2,add,ok.1.2,
          Difference.computed start add.kept (of_decide_eq_true ok.2)⟩

theorem Calculation.recovers (ok : Calculation p back r a b) :
    Shift.Applied p.system p.kind a r.amount back false (.normal b) :=
  ok.measured.recovers

theorem Calculation.initial (ok : Calculation p back r a b) :
    let f := r.start.prepare p.system.eras p.kind
    f.incomplete p.system.eras p.kind = false ∧ Resolved f p.system p.kind a :=
  Civil.created ok.fromDate

theorem family (k : CalendarYear.Kind) (v : DateValue) : (payload k v).family = k.family := by
  cases k <;> rfl

end JsProof.Test262.TemporalLunarDelta
