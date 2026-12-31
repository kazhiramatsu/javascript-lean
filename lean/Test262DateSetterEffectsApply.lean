import Test262DateSetterEffectsEdit

/-! Resolve each setter before evaluating its arguments. The brand check
and the update run on the extended heap with the original Date slot.
The exact caller-visible result is NaN in every branch here. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

inductive Resolved (w : W) (i : ObjectId) : Setter → Prop where
  | regular : DateTable.Invoked table (.set utc f) w i →
      Resolved w i (.regular utc f)
  | legacy : AnnexDate.Invoked .writeYear w i → Resolved w i .legacy

inductive Issued (env : Scope) (w : W) (i : ObjectId) (args : List V) (bad : Bool) :
    Setter → W → Prop where
  | regular : Update (.set utc f) (coerce env) w i args (.normal .invalid) t →
      enter w (.object i) args (setter (.set utc f) (coerce env)) =
        some (.normal .invalid,t) →
      Issued env w i args bad (.regular utc f) t
  | legacy : AnnexDate.YearWrite (coerce env) args w i (seed bad) .invalid .invalid t →
      Issued env w i args bad .legacy t

variable {w t : W} {env : Scope} {xs : List Input} {vs : List V} {i : ObjectId}
  {bad : Bool} {k : Setter}

theorem resolved (live : Active w) (obj : Holds table.realm w i (seed bad))
    (pos : 0 < k.arity) : Resolved w i k := by
  cases k with
  | regular utc f => exact .regular (DateTable.invoked live.ready.base (listed pos) obj.node)
  | legacy => exact .legacy (live.ready.invoked obj .writeYear)

theorem regular {utc : Bool} {f : Field} (obj : Holds table.realm w i (seed bad))
    (bound : Bound w env xs vs) (walk : Visits env w xs vs t)
    (nonempty : 0 < xs.length) (fits : xs.length ≤ f.arity) :
    Issued env w i vs bad (.regular utc f) ((result bad f).after t i) := by
  have pos : 0 < (Method.set utc f).arity := Nat.lt_of_lt_of_le nonempty fits
  have converted := walk.converted
  have step : Update (.set utc f) (coerce env) w i vs (.normal (result bad f).result)
      ((result bad f).after t i) := by
    apply Update.normal obj.slot (Nat.ne_of_gt pos) _ (edit_invalid bad utc nonempty fits)
    rw [supplied_eq (m:=.set utc f) bound nonempty fits]
    exact converted
  rw [result_invalid] at step
  exact .regular step step.run

theorem slot (obj : Holds table.realm w i (seed bad)) (f : Field) :
    Holds table.realm ((result bad f).after w i) i .invalid := by
  unfold result
  split
  · next leave =>
    have yes := (Bool.and_eq_true_iff.mp leave).1
    cases yes
    exact obj
  · exact ⟨obj.node,w.put_here _ _,trivial⟩

theorem activeAfter (live : Active w) (obj : Holds table.realm w i (seed bad)) (a : Edit) :
    Active (a.after w i) := by
  cases a with
  | leave => exact live
  | store => exact live.put obj _

theorem legacy (live : Active w) (obj : Holds table.realm w i (seed bad))
    (bound : Bound w env xs vs) (walk : Visits env w xs vs (after w xs))
    (nonempty : 0 < xs.length) (fits : xs.length ≤ 1) :
    Issued env w i vs bad .legacy ((after w xs).put i .invalid) := by
  have all := walk.converted.eval
  have first : coerce env (LegacyYear.first vs) w =
      some (.normal .invalid,after w xs) := by
    have size := bound.size
    cases xs with
    | nil => cases nonempty
    | cons a xs =>
      have single : xs = [] := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ fits))
      subst xs
      cases vs with
      | nil => cases size
      | cons v vs =>
        have tail : vs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj size)
        subst vs
        change coerce env v w = _
        cases got : coerce env v w with
        | none => rw [convert,got] at all;cases all
        | some pair =>
          obtain ⟨c,u⟩ := pair
          rw [convert,got] at all
          cases c <;> cases all
          rfl
  exact .legacy (AnnexDate.year_write live.ready obj (f:=coerce env) (args:=vs) first
    (live.replace _).ready obj.node (legacy_invalid bad)).1

end JsProof.Test262.DateSetterEffects
