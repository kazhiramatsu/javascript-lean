import FlowClassCommandGuard
import FlowClassLinearScope
import FlowClassLinearFallback
import FlowClassProxyChain
import FlowClassOrdinaryTag
import FlowClassLineage
import FlowClassDescriptorDefine
import FlowClassOrdinarySet
import FlowClassRemove
import Test262ObjectTag

/-! Use separate storage for lexical and script-global names.
    Uninitialized lexical slots do not fall through to the global. -/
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

abbrev Code := Flow.Linear.Code World
abbrev Answer := Objects.Completion V

def variableAt (x : String) : Code V :=
  .read fun h =>
  match lexical h x with
  | some v => fetch v .done
  | none =>
    fetch (h.node globalId) fun o =>
    match o.own (key x) with
    | some (.data v true true false) => .done v
    | _ => .blocked "not a global variable"

theorem variable_effect (x h) :
    Reads h (variableAt x) (lookup h x) := by
  rw [Reads,variableAt,effect,lookup]
  cases lexical h x with
  | some v => cases v <;> rfl
  | none =>
    dsimp only
    cases h.node globalId with
    | none => rfl
    | some o =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases o.own (key x) with
      | none => rfl
      | some d =>
        cases d with
        | data v w e c => cases w <;> cases e <;> cases c <;> rfl
        | accessor => rfl

def bindName (isLet : Bool) (x : String) : Code Unit :=
  .read fun h =>
  insist (binding x && (lexical h x).isNone) <|
  fetch (h.node globalId) fun o =>
  insist (o.extensible && (o.own (key x)).isNone) <|
  if isLet then .write (lexicalWrite h x none) (.done ())
  else .write (h.setNode globalId (o.put (key x) (.data .undef true true false))) (.done ())

theorem bound (isLet x h) :
    effect (bindName isLet x) h = (reserve h isLet x).map receipt := by
  rw [bindName,effect,reserve]
  apply allow
  intro _
  apply found
  intro o
  apply allow
  intro _
  cases isLet <;> rfl

def declareOne : Command → Code Unit
  | .declare isLet x _ => bindName isLet x
  | _ => .done ()

theorem declared (c h) : effect (declareOne c) h = (prepare h c).map receipt := by
  cases c with
  | declare => exact bound _ _ _
  | _ => rfl

def save (x : String) (v : V) (first := false) : Code Unit :=
  .read fun h =>
  match lexical h x with
  | some slot =>
    insist (decide (slot.isNone = first)) <| .write (lexicalWrite h x (some v)) (.done ())
  | none =>
    insist (!first) <|
    fetch (h.node globalId) fun o =>
    match o.own (key x) with
    | some (.data _ true true false) =>
      .write (h.setNode globalId (o.put (key x) (.data v true true false))) (.done ())
    | _ => .blocked "not a global variable"

theorem saved (x v first h) : effect (save x v first) h = (write h x v first).map receipt := by
  rw [save,effect,write]
  cases lexical h x with
  | some slot =>
    dsimp only
    apply allow
    exact fun _ => rfl
  | none =>
    dsimp only
    apply allow
    intro _
    apply found
    intro o
    cases o.own (key x) with
    | none => rfl
    | some d =>
      cases d with
      | data _ w e c => cases w <;> cases e <;> cases c <;> rfl
      | accessor => rfl

end JsProof.Test262.ObjectTag.TagFlow
