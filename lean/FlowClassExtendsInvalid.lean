import FlowClassExtendsReject
import FlowClassDefaultWrites

/-! Adding an own prototype property cannot make a built-in method
    constructible. Repeat the identity check after each effect, then
    remove the newly created property. -/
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

def getAbs : Code ObjectId :=
  .read fun h =>
  fetch (ObjectBox.lookup h "Math") fun
    | .object id => (ObjectBox.BoxFlow.load id (key "abs")).bind fun
      | .object fn => .done fn
      | _ => .blocked "missing Math.abs"
    | _ => .blocked "missing Math"

theorem abs_effect (h) : effect getAbs h = (absId h).map fun id => (id,h) := by
  rw [getAbs,effect,absId]
  cases ObjectBox.lookup h "Math" with
  | none => rfl
  | some v =>
    cases v with
    | object id =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [seq_effect,ObjectBox.BoxFlow.load_effect]
      cases ObjectBox.read h id (key "abs") with
      | none => rfl
      | some r => cases r <;> rfl
    | _ => rfl

def keep (id : ObjectId) (rest : Code Unit) : Code Unit :=
  getAbs.bind fun actual => insist (decide (actual = id)) rest

theorem keep_effect (id rest h) :
    effect (keep id rest) h =
      (if decide (absId h = some id) then effect rest h else none) := by
  rw [keep,seq_effect,abs_effect]
  cases absId h with
  | none => rfl
  | some v =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    by_cases yes : v = id
    · subst v; rw [decide_eq_true rfl,decide_eq_true rfl]; rfl
    · rw [decide_eq_false yes,decide_eq_false (fun e => yes (Option.some.inj e))]; rfl

def cleanup (id : ObjectId) : Code Unit :=
  (Flow.ObjectEffect.lift (fun h => Deletion.remove h id (key "prototype"))).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed prototype removal"

theorem cleanup_effect (id h) :
    effect (cleanup id) h = (do
      let (.normal true,t) ← Deletion.remove h id (key "prototype") | none
      return t).map fun t => ((),t) := by
  rw [cleanup,seq_effect,Flow.ObjectEffect.lift,Flow.Linear.action]
  cases Deletion.remove h id (key "prototype") with
  | none => rfl
  | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def invalid (p : Invalid) : Code Unit :=
  getAbs.bind fun id =>
  let denied := reject (mathOps id) (ClassBuild.BuildFlow.read noCalls)
  (denied p.primitive p.first).bind fun _ => keep id <|
  (denied (.object id) p.second).bind fun _ => keep id <|
  (ClassDefault.DefaultFlow.field id "prototype" p.prototype).bind fun _ => keep id <|
  (denied (.object id) p.last).bind fun _ => keep id (cleanup id)

theorem saved (id rest h) :
    effect (keep id rest) h = ((guard (decide (absId h = some id)) : Option Unit) >>=
      fun _ => effect rest h) := by
  rw [keep_effect]
  cases decide (absId h = some id) <;> rfl

theorem invalid_effect (p) :
    effect (invalid p) mathRealm = p.run.map fun t => ((),t) := by
  rw [invalid,seq_effect,abs_effect,Invalid.run]
  cases absId mathRealm with
  | none => rfl
  | some id =>
    have ok : Reads machine (mathOps id) (ClassBuild.BuildFlow.read noCalls) :=
      ClassBuild.BuildFlow.reads no_calls (fun _ _ => rfl)
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [seq_effect,reject_effect ok]
    cases expect (mathOps id) mathRealm p.primitive p.first with
    | none => rfl
    | some h =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [saved]
      cases (guard (decide (absId h = some id)) : Option Unit)
      · rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [seq_effect,reject_effect ok]
      cases expect (mathOps id) h (.object id) p.second with
      | none => rfl
      | some t =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        rw [saved]
        cases (guard (decide (absId t = some id)) : Option Unit)
        · rfl
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [seq_effect,ClassDefault.DefaultFlow.field_effect]
        cases ClassDefault.putField t id "prototype" p.prototype with
        | none => rfl
        | some w =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
          rw [saved]
          cases (guard (decide (absId w = some id)) : Option Unit)
          · rfl
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [seq_effect,reject_effect ok]
          cases expect (mathOps id) w (.object id) p.last with
          | none => rfl
          | some u =>
            dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
            rw [saved]
            cases (guard (decide (absId u = some id)) : Option Unit)
            · rfl
            exact cleanup_effect id u

end JsProof.Test262.ClassExtends.ExtendsFlow
