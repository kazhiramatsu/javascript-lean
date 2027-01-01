import FlowClassTagCall

/-! Evaluate expression operands through the same world as method
    calls. The separately checked object address must be ordinary. -/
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

def own : Code V :=
  builtin.bind fun
    | .object id =>
      .read fun h => fetch (h.node id) fun fn => .done (flag (fn.own (key "prototype")).isSome)
    | _ => .blocked "missing intrinsic"

theorem own_effect (h) : Reads h own (ownPrototype h) := by
  have seen := builtin_effect h
  unfold Reads at seen ⊢
  rw [own,sequence,seen,ownPrototype]
  cases intrinsic h with
  | none => rfl
  | some v =>
    cases v with
    | object id =>
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
      cases h.node id <;> rfl
    | _ => rfl

def term : Term → Code V
  | .invoke a =>
    (invokeTag a).bind fun
      | .normal v => .done v
      | _ => .blocked "expected a normal call"
  | .value v => expression v
  | .hasPrototype => own

theorem term_effect (e h) : effect (term e) h = e.normal h := by
  cases e with
  | value v => exact evaluated v h
  | hasPrototype =>
    have seen := own_effect h
    unfold Reads at seen
    rw [term,seen,Term.normal]
    cases ownPrototype h <;> rfl
  | invoke a =>
    rw [term,sequence,invoke_effect,Term.normal]
    cases a.run h with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem result {e h v t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (term e) h)
      (Flow.VM.start (.done v) t) ↔ Term.Result h e v t := by
  rw [Flow.Linear.trace_iff,term_effect,term_iff]

def slot (e : Expr) : Code ObjectId :=
  (expression e).bind fun
    | .object i => .read fun t =>
      insist (decide (link t i = .ordinary)) (.done i)
    | _ => .blocked "ordinary receiver required"

theorem slot_effect (e h) : effect (slot e) h = address h e := by
  rw [slot,sequence,evaluated,address]
  cases evaluate h e with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases v with
    | object i =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      cases decide (link t i = .ordinary) <;> rfl
    | _ => rfl

def attributeAt (id : ObjectId) (cfg : Option Bool) : Attribute → Code Unit
  | .data expr => (expression expr).bind fun v => installTag id cfg false v
  | .getter body =>
    (register (.getter body)).bind fun fn => installTag id cfg true (.object fn)

theorem attribute_effect (id cfg a h) :
    effect (attributeAt id cfg a) h = (a.write h id cfg).map receipt := by
  cases a with
  | data expr =>
    rw [attributeAt,sequence,evaluated,Attribute.write]
    cases evaluate h expr with
    | none => rfl
    | some pair => cases pair; exact installed _ _ _ _ _
  | getter body =>
    rw [attributeAt,sequence,register_effect,Attribute.write]
    exact installed _ _ _ _ _

end JsProof.Test262.ObjectTag.TagFlow
