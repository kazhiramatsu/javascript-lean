import FlowClassTrapFrameEnter

/-! Return from a trap into the same store. Deletion and prevention modify
    the target. Construction first validates the callee and evaluates its operands. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def created (o : Object) : Code Reply :=
  (fresh o).bind fun i => .done (.value (.object i))

theorem created_effect (o s) : effect (created o) s = some (freshResult s o) := rfl

def returning (f : Frame) : Exit → Code Reply
  | .term x => (term f x).bind fun v => .done (.value v)
  | .object => created dataObject
  | .add field x y =>
    fetch (f.resolve x) fun
    | .primitive (.number a) => fetch (f.resolve y) fun
      | .primitive (.number b) => fetch (CallbackScripts.exactAdd a b) fun z =>
        created (dataObject.put (key field) (.fresh (.primitive (.number z))))
      | _ => .blocked "expected a numeric right operand"
    | _ => .blocked "expected a numeric left operand"
  | .remove x prop => fetch (f.target x) fun o =>
    fetch (f.resolve prop) fun v => fetch (toKey v) fun k =>
    insist (!(o.own k).any (fun d => !d.configurable)) <|
      .write (f.store.replace f.store.target (o.erase k)) (.done (.value (flag true)))
  | .has prop x => fetch (f.target x) fun o =>
    fetch (f.resolve prop) fun v => fetch (toKey v) fun k =>
    fetch (containsKey o k) fun b => .done (.value (flag b))
  | .own x prop => fetch (f.target x) fun o =>
    fetch (f.resolve prop) fun v => fetch (toKey v) fun k =>
    .done (.descriptor (o.own k))
  | .extensible x => fetch (f.target x) fun o => .done (.value (flag o.extensible))
  | .prevent x => fetch (f.target x) fun o =>
    .write (f.store.replace f.store.target {o with extensible := false})
      (.done (.value (.object f.store.target)))
  | .keys which x => fetch (f.target x) fun o => .done (.keys (which.collect o o.ownKeys))
  | .construct x args => fetch (f.owner x) fun i =>
    fetch (f.store.fn i) fun
    | .empty => (terms f args).bind fun _ =>
      (fresh dataObject).bind fun parent => created {prototype := some parent}
    | _ => .blocked "expected an empty constructor"

theorem returning_effect (f e) : effect (returning f e) f.store = leave f e := by
  cases e with
  | term x =>
    rw [returning,leave]
    apply (term_read f.store f x).then_do
    intro _
    rfl
  | object => rfl
  | add =>
    rw [returning,leave]
    apply Reads.visit
    intro x
    cases x <;> try rfl
    rename_i d
    cases d <;> try rfl
    apply Reads.visit
    intro y
    cases y <;> try rfl
    rename_i d
    cases d <;> try rfl
    apply Reads.visit
    intro _
    rfl
  | remove =>
    rw [returning,leave]
    apply Reads.visit
    intro o
    apply Reads.visit
    intro v
    apply Reads.visit
    intro k
    cases !(o.own k).any (fun d => !d.configurable) <;> rfl
  | has | own | extensible | prevent | keys =>
    rw [returning,leave]
    repeat (apply Reads.visit; intro)
    rfl
  | construct x args =>
    rw [returning,leave]
    apply Reads.visit
    intro i
    apply Reads.visit
    intro fn
    cases fn with
    | empty =>
      apply (terms_read f.store f args).then_do
      intro _
      rfl
    | _ => rfl

end JsProof.Test262.ProxyCall.TrapFlow
