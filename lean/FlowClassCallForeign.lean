import FlowClassCallReflect
import Test262SuperCallsForeign

/-! Model the separate realm's object prototype and new target.
    Updating the target's own prototype property to null happens
    before constructor selection. The final observation checks the
    object's actual prototype against the expected realm. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def realm : Code Unit :=
  (make {}).bind fun _ =>
  (make {(ObjectBox.functionObject 0) with prototype := some otherObject}).bind fun _ =>
  let dynamic := {(ObjectBox.functionObject 0) with prototype := some otherFunction}
  (make (dynamic.put (key "prototype") (.data (.object (target+1)) true false false))).bind fun _ =>
  (make {prototype := some otherObject, properties :=
    [(key "constructor",.data (.object target) true false true)]}).bind fun _ =>
  .done ()

theorem realm_effect : effect realm SuperErrors.initial = some ((),foreignStart) := rfl

def nullPrototype : Code (Objects.Completion Bool) :=
  .read fun h => Flow.OrdinaryAccess.set noCalls target (key "prototype") (.primitive .null)
    (.object target) h.nodes.length

theorem null_effect : effect nullPrototype foreignStart = changed := by
  rw [nullPrototype,effect]
  exact effect_of_implements (Flow.OrdinaryAccess.set_iff no_calls ..) _

def prepare : Code Entry :=
  realm.bind fun _ =>
  nullPrototype.bind fun
    | .normal true =>
      (derivedEntry (.given []) .empty (some target)).bind fun e =>
      (forwardArray []).bind fun _ =>
      .read fun w => .done {
        plan := {e.plan with origin := .foreign, fallback := otherObject}, heap := w}
    | _ => .blocked "new target prototype not writable"

theorem prepare_effect :
    effect prepare SuperErrors.initial = foreignEntry.map (fun e => (e,e.heap)) := by
  unfold prepare foreignEntry
  rw [sequence,realm_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,null_effect]
  cases changed with
  | none => rfl
  | some r =>
    rcases r with ⟨⟨_|_⟩|_|_,h⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,derived_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,forward_array]
    cases reflect (derived h (.given []) .empty (some target)).heap [] <;> rfl

def realmCheck (expected : ProtoRealm.Origin) : Code Unit :=
  prepare.bind fun e =>
  (call e.plan).bind fun id =>
  (Flow.ObjectEffect.lift fun h => Objects.Lineage.objectGet ObjectBox.realm h (.object id)).bind fun
    | .normal observed => insist (decide (observed = .object (expectedId expected))) (.done ())
    | _ => .blocked "unexpected prototype query exception"

theorem realm_check (expected) :
    effect (realmCheck expected) SuperErrors.initial =
      (foreign expected).map (fun t => ((),t)) := by
  unfold realmCheck foreign
  rw [sequence,prepare_effect]
  cases foreignEntry with
  | none => rfl
  | some e =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,call_effect]
    cases e.run with
    | none => rfl
    | some r =>
      rcases r with ⟨id,w⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (Flow.ObjectEffect.atomic _)]
      cases Objects.Lineage.objectGet ObjectBox.realm w (.object id) with
      | none => rfl
      | some r =>
        rcases r with ⟨status,t⟩
        cases status with
        | normal observed =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (observed = .object (expectedId expected)) <;> rfl
        | _ => rfl

end JsProof.Test262.SuperCalls.CallFlow
