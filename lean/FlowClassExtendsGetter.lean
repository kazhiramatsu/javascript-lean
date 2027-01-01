import FlowClassExtendsCount

/-! Two class evaluations reuse the bound function. The second
    accessor replaces the first after a successful class definition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)
open Flow.Linear renaming sequence → seq_effect

def second (id : ObjectId) (p : Getter) : Code Unit :=
  .read fun w => insist (decide (ObjectBox.lookup w "calls" = some (num p.want))) <|
  .write (put w "calls" (num p.reset)) <|
  (counted id p.second).bind fun out =>
  insist (p.expected.accepts out) <|
  .read fun t => insist (decide (ObjectBox.lookup t "calls" = some (num p.after))) (.done ())

theorem second_effect (id p w) :
    effect (second id p) w = (do
      guard (decide (ObjectBox.lookup w "calls" = some (num p.want)))
      let (out,t) ← count (put w "calls" (num p.reset)) id p.second
      guard (p.expected.accepts out)
      guard (decide (ObjectBox.lookup t "calls" = some (num p.after)))
      return t).map fun t => ((),t) := by
  rw [second,effect]
  cases decide (ObjectBox.lookup w "calls" = some (num p.want))
  · rfl
  dsimp only [guard,insist,Option.pure_def]
  rw [ite_eq_left rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
  rw [seq_effect,counted_effect]
  cases count (put w "calls" (num p.reset)) id p.second with
  | none => rfl
  | some pair =>
    rcases pair with ⟨out,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases p.expected.accepts out
    · rfl
    rw [ite_eq_left rfl,effect]
    cases decide (ObjectBox.lookup t "calls" = some (num p.after)) <;> rfl

def getter (p : Getter) : Code Unit :=
  ordinary.bind fun ids =>
  (counted ids.2 p.first).bind fun
    | .normal parent =>
      (ClassBuild.BuildFlow.build "C" parent).bind fun _ => second ids.2 p
    | _ => .blocked "initial heritage rejected"

theorem getter_effects (p) :
    effect (getter p) p.startHeap = p.run.map fun t => ((),t) := by
  rw [getter,seq_effect,ordinary_effect,Getter.run]
  cases boundPlain p.startHeap with
  | none => rfl
  | some triple =>
    rcases triple with ⟨_,id,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [seq_effect,counted_effect]
    cases count h id p.first with
    | none => rfl
    | some pair =>
      rcases pair with ⟨out,t⟩
      cases out with
      | normal parent =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [seq_effect,ClassBuild.BuildFlow.build_effect]
        cases ClassBuild.build t "C" parent with
        | none => rfl
        | some result => exact second_effect id p result.2
      | _ => rfl

end JsProof.Test262.ClassExtends.ExtendsFlow
