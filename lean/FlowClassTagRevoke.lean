import FlowClassTagAllocate

/-! Revoke is idempotent. The call to the revoker is still
    observable when the same handle is used more than once. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag.TagFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def disable (proxy : ObjectId) : Code Unit :=
  .read fun h =>
  if h.extra.revoked.contains proxy then .done ()
  else .write {h with extra := {h.extra with revoked := proxy::h.extra.revoked}} (note (.revoke proxy))

theorem disabled (proxy h) : effect (disable proxy) h = some ((),revoke h proxy) := by
  rw [disable,effect,revoke]
  cases h.extra.revoked.contains proxy <;> rfl

def release (x : String) : Code Unit :=
  (variableAt x).bind fun
    | .object i =>
      .read fun h =>
      insist (h.extra.handles.contains i) <|
      fetch (h.node i) fun o =>
      match o.own (key "revoke") with
      | some (.data (.object fn) ..) =>
        match callback h fn with
        | some (.revoke target) =>
          (note (.callback fn (.object i) [])).bind fun _ => disable target
        | _ => .blocked "unknown revoker"
      | _ => .blocked "missing revoke method"
    | _ => .blocked "missing proxy handle"

theorem released (x h) : effect (release x) h = (revokeHandle h x).map receipt := by
  rw [release,revokeHandle]
  apply after (variable_effect x h)
  intro v
  cases v with
  | object i =>
    dsimp only [effect]
    apply allow
    intro _
    apply found
    intro o
    cases o.own (key "revoke") with
    | none => rfl
    | some d =>
      cases d with
      | accessor => rfl
      | data u _ _ _ =>
        cases u with
        | object fn =>
          dsimp only
          cases callback h fn with
          | none => rfl
          | some a =>
            cases a with
            | revoke target => exact disabled target (record h (.callback fn (.object i) []))
            | _ => rfl
        | _ => rfl
  | _ => rfl

end JsProof.Test262.ObjectTag.TagFlow
