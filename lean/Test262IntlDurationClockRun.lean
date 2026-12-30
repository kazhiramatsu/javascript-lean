import Test262IntlDurationClockBatch
import Test262IntlDurationClockRead

/-!
Resolve the clock once for a whole iteration and certify every partition against the independent Test262 helper. A nonzero exact subsecond amount can force the intervening minute even when no fractional digits will be printed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationClock
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationPattern (direct)
open IntlDurationStyles (Success object Bag)
open Styles (text Slots)

def options : Config → Bag
  | .precise => some [("style",text "digital")]
  | .hour auto zero =>
    let display := if auto then [("minutesDisplay",text "auto"),("secondsDisplay",text "auto")] else []
    let fraction := if zero then [("fractionalDigits",Objects.Value.primitive (.number (.ofNat 0)))] else []
    some ([("hours",text "numeric")] ++ display ++ fraction)

def compliant (s t : Slots) (xs : Input) : Bool :=
  decide (Helper.projected t (direct xs) = some (Spec.build colon s (direct xs)))

def accepts (cfg : Config) (rows : List Input) (two : Bool) :=
  match Styles.resolve (object (options cfg)) two with
  | some ⟨_,.ok s⟩ =>
    match Helper.read s with
    | some t => rows.all (compliant s t)
    | _ => false
  | _ => false

def verify (p : Program) : Bool :=
  match batch p with
  | some rows => accepts p.config rows false && accepts p.config rows true
  | none => false

inductive Evaluated (s : Slots) : List Input → Prop where
  | done : Evaluated s []
  | next : Agreement s (direct xs) → Evaluated s rows → Evaluated s (xs::rows)

theorem evaluated {s t rows} (publicFields : Helper.read s = some t)
    (all : rows.all (compliant s t) = true) : Evaluated s rows := by
  induction rows with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    refine .next (Render.agreed ?_) (ih all.2)
    rw [Render.check,publicFields]
    exact all.1

structure Run (cfg : Config) (rows : List Input) (two : Bool) (s : Slots) : Prop where
  create : Success .en (options cfg) two s
  fields : ∀ l n k, k ∈ Helper.names →
    Intl.ResultField.Visible (IntlDurationStyles.returned (options cfg) s l n)
      (IntlDurationStyles.atOptions (options cfg)).nodes.length k (s.project k)
  loop : Evaluated s rows

theorem run {cfg rows two} (ok : accepts cfg rows two = true) : ∃ s, Run cfg rows two s := by
  rw [accepts] at ok
  cases eq : Styles.resolve (object (options cfg)) two with
  | none => rw [eq] at ok;cases ok
  | some a =>
    obtain ⟨ks,r⟩ := a
    rw [eq] at ok
    cases r with
    | error => cases ok
    | ok s =>
      have init := IntlDurationStyles.success .en eq (s:=s) rfl
      refine ⟨s,init,fun l n => ?_,?_⟩
      · exact Helper.readOnly s (Heap.allocate_preserves (IntlDurationStyles.stable _).root _)
          (init.output l n).node
      · change (match Helper.read s with
          | some t => rows.all (compliant s t)
          | _ => false) = true at ok
        cases fields : Helper.read s with
        | none => rw [fields] at ok;cases ok
        | some t => rw [fields] at ok;exact evaluated fields ok

def Passed (p : Program) : Prop := ∃ rows, Ready p rows ∧ ∀ two, ∃ s, Run p.config rows two s

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify] at ok
  cases h : batch p with
  | none => rw [h] at ok;cases ok
  | some rows =>
    rw [h] at ok
    have both := Bool.and_eq_true _ _ |>.mp ok
    refine ⟨_,ready h,?_⟩
    intro two
    cases two
    · exact run both.1
    · exact run both.2

theorem seconds_force_middle {s d} (hours : (Spec.shown s d .hours).hours = true)
    (positive : Spec.seconds s d ≠ 0) :
    (Spec.shown s d .hours).minutes = true := by
  apply Spec.bridge hours
  rw [Spec.shown]
  dsimp only
  rw [decide_eq_true positive]
  rfl
end JsProof.Test262.IntlDurationClock
