import FlowClassPoisonMethods
import FlowClassLinearGuard

/-! Establish the unchanged heap of the inherited constructor read
    before continuing from that same heap into the method call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperPoison.PoisonFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout Dispatcher)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def probe (mode : LayoutMode) (msg source : Text) (expected : Brand) (tag : Text) : Code Unit :=
  (table mode).bind fun _ =>
  insist (source.all (· < 128)) <|
  insist (decide (lower source = GeneratorMeta.ascii "constructor")) <|
  (inherited mode msg source).bind fun
    | .normal ctor =>
      insist (decide (ctor = .object expected.ctor)) <|
      (called mode msg).bind fun
        | .normal text => insist (decide (text = .primitive (.text tag))) (.done ())
        | _ => .blocked "toString failed"
    | _ => .blocked "inherited constructor access failed"

theorem probe_effect (mode msg source expected tag) :
    effect (probe mode msg source expected tag) (ready mode) =
      (methodTest mode msg source expected tag).map receipt := by
  rw [probe,sequence,table_effect,methodTest]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  have law : ∀ x : Code Unit, insist true x = x := fun _ => rfl
  cases source.all (· < 128) with
  | false => rfl
  | true =>
    cases correct : decide (lower source = GeneratorMeta.ascii "constructor") with
    | false => rfl
    | true =>
      rw [law,law]
      rw [sequence,inherited_effect,inherited_constructor mode msg (of_decide_eq_true correct)]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (Objects.Value.object Brand.ordinary.ctor = .object expected.ctor) with
      | false => rfl
      | true =>
        rw [law]
        rw [sequence,called_effect,(described mode msg).1]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (GeneratorMeta.str "[object Object]" = .primitive (.text tag)) <;> rfl

end JsProof.Test262.SuperPoison.PoisonFlow
