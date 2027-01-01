import FlowClassProxyLinkValues

/-! The callback and the default forwarding path share the same
    ordinary SetPrototypeOf walk. Close changes only extensibility.
    A denied update leaves the store unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyPrototype.LinkFlow
open Objects
open GeneratorMeta (V Store key str flag num)
open ProxyCall (Env bind change dataObject arrayObject)
open Flow.Linear (sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def graph : Flow.Linear.Cell World Store where
  get := World.heap
  put s h := {s with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def update (i : ObjectId) (proto : Option ObjectId) : Code Bool :=
  .read fun s =>
  insist (decide (i > regexProto) && s.permitted proto) <|
  (ordinary i).bind fun _ =>
  (graph.embed (Flow.PrototypeGraph.set i proto)).bind fun
  | .normal b => .done b
  | _ => .blocked "abrupt ordinary prototype update"

theorem updated (i proto s) : Flow.Linear.effect (update i proto) s = setParent s i proto := by
  rw [update,Flow.Linear.effect,setParent]
  cases (decide (i > regexProto) && s.permitted proto) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl]
    dsimp only [guard,Option.bind_eq_bind,Option.bind_some,ite_true,pure]
    apply (ordinary_effect i s).then_do
    intro _
    rw [sequence,Flow.Linear.Cell.embedded,effect_of_implements (Flow.PrototypeGraph.set_iff ..)]
    dsimp only [graph]
    cases Prototypes.set s.heap i proto with
    | none => rfl
    | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

def prevent (i : ObjectId) : Code Unit :=
  insist (decide (i > regexProto)) <|
  (ordinary i).bind fun o =>
  .read fun s => .write {s with heap := s.heap.setNode i {o with extensible := false}} (.done ())

theorem prevented (i s) : Flow.Linear.effect (prevent i) s = (close s i).map receipt := by
  rw [prevent,close]
  apply given
  intro _
  apply after (ordinary_effect i s)
  exact fun _ => rfl

def push (i : ObjectId) (units : Values.Text) : Code Unit :=
  (ordinary i).bind fun o =>
  insist (o.extensible && o.prototype == some arrayProto) <|
  .read fun s => fetch (find i s.arrays) fun xs =>
    let items := xs ++ [.primitive (.text units)]
    let obj := {arrayObject items.length items with prototype := some arrayProto}
    .write {s with heap := s.heap.setNode i obj,arrays := (i,items)::s.arrays} (.done ())

theorem pushed (i units s) : Flow.Linear.effect (push i units) s = (s.push i units).map receipt := by
  rw [push,World.push]
  apply after (ordinary_effect i s)
  intro o
  apply allow
  intro _
  rw [Flow.Linear.effect]
  apply found
  exact fun _ => rfl

end JsProof.Test262.ProxyPrototype.LinkFlow
