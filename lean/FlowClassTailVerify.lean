import FlowClassTailWalk

/-! The helper probes enumerability by scanning keys. It then
    deletes the property and checks the resulting descriptor on the
    same object, without restoring the original heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreateTail.TailFlow
open Values (Text)
open Objects
open GeneratorMeta (V key str flag num)
open ObjectCreate (World address evaluate assign hooks postInc record quietChain)
open ObjectCreate.CreateFlow (Code)
open Flow.Linear (effect machine sequence fetch insist isolate effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

def scan (o : Object) (k : Key) : List Key → Code Bool
  | [] => .done false
  | next::rest => .read fun _ =>
    if decide (k = next) && Creation.visible o next then .done true else scan o k rest

theorem scan_effect (o k keys h) :
    effect (scan o k keys) h = some (ObjectCreate.watched o k keys,h) := by
  induction keys with
  | nil => rfl
  | cons next rest ih =>
    rw [scan,effect,ObjectCreate.watched]
    cases decide (k = next) && Creation.visible o next with
    | false => exact ih
    | true => rfl

def remove (i : ObjectId) (k : Key) (c : Bool) : Code Unit :=
  (Flow.OrdinaryAccess.remove i k).bind fun
    | .normal deleted =>
      insist (decide (deleted = c)) <|
      .read fun t =>
      fetch (t.node i) fun current =>
      insist (decide ((current.own k).isNone = c)) (.done ())
    | _ => .blocked "abrupt deletion"

theorem removed (i k c h) : effect (remove i k c) h =
    (do
      let (.normal deleted,t) ← Test262.Properties.delete h i k | none
      guard (decide (deleted = c))
      let current ← t.node i
      guard (decide ((current.own k).isNone = c))
      return t).map receipt := by
  rw [remove,sequence,effect_of_implements (Flow.OrdinaryAccess.remove_iff ..)]
  cases Test262.Properties.delete h i k with
  | none => rfl
  | some pair =>
    rcases pair with ⟨reply,t⟩
    cases reply with
    | normal deleted =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      apply allow
      intro _
      rw [effect]
      apply found
      intro _
      apply allow
      exact fun _ => rfl
    | _ => rfl

def probe (obj : String) (field : Text) (e c : Bool) : Code Unit :=
  (ObjectCreate.CreateFlow.base (.slot obj)).bind fun i =>
  .read fun h =>
  insist (h.extra.created.contains i) <|
  fetch (h.node i) fun o =>
  fetch (o.own (.string field)) fun d =>
  insist (decide (d.enumerable = e)) <|
  (ObjectCreate.CreateFlow.quietParents h.nodes.length o.prototype).bind fun quiet =>
  insist quiet <|
  (scan o (.string field) o.ownKeys).bind fun visible =>
  insist (decide (visible = e)) <|
  insist (decide (d.configurable = c)) <|
  remove i (.string field) c

theorem verified (obj field e c h) :
    effect (probe obj field e c) h = (verify h obj field e c).map receipt := by
  rw [probe,verify]
  apply after (ObjectCreate.CreateFlow.base_effect (.slot obj) h)
  intro i
  rw [effect]
  apply allow
  intro _
  apply found
  intro o
  apply found
  intro d
  apply allow
  intro _
  apply observed (ObjectCreate.CreateFlow.quiet_effect _ _ _)
  apply allow
  intro _
  apply observed (scan_effect _ _ _ _)
  apply allow
  intro _
  apply allow
  intro _
  exact removed _ _ _ _

end JsProof.Test262.ObjectCreateTail.TailFlow
