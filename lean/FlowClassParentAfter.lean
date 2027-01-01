import FlowClassParentEarly
import FlowClassDefaultConstruct

/-! After super(), the returned instance must equal the this binding.
    The constructor increments the call counter, reads the superclass
    property, then checks its own fall-through completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassSuper.ParentFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperErrors.ErrorFlow (current current_iff finish finish_effect)
open SuperMethod.MethodFlow (constructThis instance_effect)
open ClassDefault.DefaultFlow (create create_effect field field_effect bump bump_effect)

def declareBoth (d : Constructor) : Code (Layout × Layout) :=
  (create "B" 0 none).bind fun base =>
  (field base.prototype "x" (num d.field)).bind fun _ =>
  (create "C" 0 (some base)).bind fun cls =>
    .done (base,cls)

theorem declare_effect (d) :
    effect (declareBoth d) d.startHeap =
      d.setup.map (fun r => ((r.1,r.2.1),r.2.2)) := by
  rw [declareBoth,sequence,create_effect,Constructor.setup]
  cases ClassDefault.newClass d.startHeap "B" 0 none with
  | none => rfl
  | some r =>
    rcases r with ⟨base,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,field_effect]
    cases ClassDefault.putField h base.prototype "x" (num d.field) with
    | none => rfl
    | some t =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,create_effect]
      cases ClassDefault.newClass t "C" 0 (some base) with
      | none => rfl
      | some r => cases r; rfl

def property (cls : Layout) : Code Answer :=
  Flow.OrdinaryReference.evaluate plain noCalls cls.prototype current
    (.done (.normal (.primitive (.text getterName.text))))

theorem property_effect (cls h) :
    effect (property cls) h =
      Objects.SuperRef.evaluate plain cls.prototype Delete.current getterName.index h :=
  effect_of_implements (Flow.OrdinaryReference.evaluate_iff _ no_calls
    current_iff (Implements.done _)) _

def verify (d : Constructor) (self : ObjectId) (cls : Layout) : Code Unit :=
  .read fun w =>
  insist (decide (ObjectBox.lookup w Delete.thisName = some (.object self))) <|
  (property cls).bind fun
    | .normal v =>
      insist (decide (v = num d.seen)) <|
        finish.bind fun
          | .normal obj =>
            insist (decide (obj = .object self)) <|
              .read fun t => insist (decide (ObjectBox.lookup t "calls" = some (num d.count)))
                (.done ())
          | _ => .blocked "constructor did not return"
    | _ => .blocked "super get failed"

def construct (d : Constructor) : Code Unit :=
  .write d.startHeap <|
    (declareBoth d).bind fun pair =>
    (constructThis pair.1 pair.2).bind fun self =>
    (bump "calls").bind fun _ => verify d self pair.2

theorem construct_effect (d) :
    effect (construct d) Delete.initial = d.after.map (fun t => ((),t)) := by
  rw [construct,effect,sequence,declare_effect,Constructor.after]
  cases d.setup with
  | none => rfl
  | some r =>
    rcases r with ⟨base,cls,h⟩
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,instance_effect]
    cases Delete.construct base cls h with
    | none => rfl
    | some r =>
      rcases r with ⟨self,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,bump_effect]
      cases ClassDefault.increment u "calls" with
      | none => rfl
      | some w =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
        rw [verify,effect]
        cases decide (ObjectBox.lookup w Delete.thisName = some (.object self))
        · rfl
        change effect (Flow.Plan.bind _ _) w = _
        rw [sequence,property_effect]
        cases Objects.SuperRef.evaluate plain cls.prototype Delete.current getterName.index w with
        | none => rfl
        | some r =>
          rcases r with ⟨out,z⟩
          cases out with
          | normal v =>
            dsimp only [Option.bind_eq_bind,Option.bind_some]
            cases decide (v = num d.seen)
            · rfl
            change effect (Flow.Plan.bind _ _) z = _
            rw [sequence,finish_effect]
            cases SuperErrors.finishDerived z with
            | none => rfl
            | some r =>
              rcases r with ⟨last,t⟩
              cases last with
              | normal obj =>
                dsimp only [Option.bind_eq_bind,Option.bind_some]
                cases decide (obj = .object self)
                · rfl
                change effect (.read _) t = _
                rw [effect]
                cases decide (ObjectBox.lookup t "calls" = some (num d.count)) <;> rfl
              | _ => rfl
          | _ => rfl

end JsProof.Test262.ClassSuper.ParentFlow
