import ObjectJSONSetupRules

set_option backward.match.sparseCases false
namespace JsProof.Objects.JSONSetup
open Reviver (Models compose fact)
open JSONWrite (finished)

variable {S : Type} {ops : Ops S}

theorem width_model (s v) : Models (width ops s v) (Width ops s v) := by
  cases v with
  | primitive | symbol => exact finished _
  | object i =>
    apply compose (fact _)
    exact fun _ _ => finished _

theorem item_model (s v) : Models (item ops s v) (Item ops s v) := by
  cases v with
  | object => exact fact _
  | symbol => exact finished _
  | primitive d =>
    cases d with
    | number n =>
      intro out
      rw [item,Item]
      constructor
      · intro ok
        cases hit : ops.writer.number n with
        | none => rw [hit] at ok; cases ok
        | some key => rw [hit] at ok; cases ok; exact ⟨key,rfl,rfl⟩
      · rintro ⟨key,yes,rfl⟩
        rw [yes]
        rfl
    | _ => exact finished _

theorem keys_model (i js seen s) :
    Models (readKeys ops i js seen s) (ReadKeys ops i js seen s) := by
  induction js generalizing seen s with
  | nil => exact finished _
  | cons j js ih =>
    rw [readKeys,ReadKeys]
    apply compose (fact _)
    intro v t
    apply compose (item_model _ _)
    exact fun _ _ => ih _ _

theorem properties_model (i array s) :
    Models (properties ops i array s) (Properties ops i array s) := by
  cases array with
  | false => exact finished _
  | true =>
    apply compose (fact _)
    exact fun _ _ => keys_model _ _ _ _

theorem choose_model (s v) : Models (choose ops s v) (Choose ops s v) := by
  cases v with
  | primitive | symbol => exact finished _
  | object i =>
    rw [choose,Choose]
    cases ops.writer.callable i with
    | true => exact finished _
    | false =>
      apply compose (fact _)
      exact properties_model _

theorem plan_model (s replacer space) :
    Models (plan ops s replacer space) (Plan ops s replacer space) := by
  apply compose (choose_model _ _)
  intro filter t
  apply compose (width_model _ _)
  exact fun _ _ => finished _

theorem run_iff {n proto s v replacer space out} :
    run ops n proto s v replacer space = some out ↔ Run ops n proto s v replacer space out := by
  apply compose (plan_model _ _ _)
  exact fun _ _ _ => JSONWrite.start_iff

theorem Run.unique {n proto s v replacer space out out'}
    (first : Run ops n proto s v replacer space out) (second : Run ops n proto s v replacer space out') :
    out = out' :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

end JsProof.Objects.JSONSetup
