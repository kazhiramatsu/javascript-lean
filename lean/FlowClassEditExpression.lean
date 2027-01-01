import FlowClassEditCall

/-! Observations of own properties, array brand and borrowed toString
    use the post-call heap. An assertion evaluates both sides in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def own (name : String) (k : Key) (test : Option Descriptor → Bool) : Code V :=
  .read fun h => fetch (SearchEffects.lookup h name) fun
  | .object i => fetch (h.node i) fun o => .done (ArrayCallback.boolean (test (o.own k)))
  | _ => .blocked "missing object"

def getTag (name : String) : Code V :=
  .read fun h => fetch (SearchEffects.lookup h name) fun
  | .object i =>
    (HookFlow.load i tagKey).bind fun
    | .normal (.object fn) =>
      insist (decide (fn = ArrayScripts.objectString)) <|
        .read fun t => .done (CallbackScripts.stringValue
          ("[object " ++ CallbackScripts.tag t (.object i) ++ "]"))
    | _ => .blocked "tag method unavailable"
  | _ => .blocked "missing tag receiver"

def expression : Expr → Code V
  | .input v => HookFlow.input v
  | .typeName a => (HookFlow.input a).bind fun v =>
      .read fun t => .done (CallbackScripts.stringValue (CallbackScripts.typeName t v))
  | .invoke c => (call c).bind fun
    | .normal v => .done v
    | _ => .blocked "editing method threw"
  | .own id k => own id k Option.isSome
  | .absent id k => own id k Option.isNone
  | .tag id => getTag id
  | .brand id => .read fun h => fetch (SearchEffects.lookup h id) fun v =>
      let flag := match v with
        | .object i => ArrayScripts.isArray (project h) i
        | _ => false
      .done (ArrayCallback.boolean flag)
  | .concat x y z => .done (.primitive (.text (x ++ y ++ z)))

theorem expression_effect (e h) : effect (expression e) h = e.eval h := by
  cases e with
  | input a => exact HookFlow.input_effect a h
  | typeName a =>
    rw [expression,Expr.eval]
    apply receiving (HookFlow.input_effect a h)
    intros
    rfl
  | invoke c =>
    rw [expression,Expr.eval]
    apply receiving (call_effect c h)
    intro result t
    cases result <;> rfl
  | own id k | absent id k =>
    rw [expression,own,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object i =>
      apply Reads.visit
      intros
      rfl
    | _ => rfl
  | tag id =>
    rw [expression,getTag,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object i =>
      apply receiving (HookFlow.load_effect i tagKey h)
      intro result _
      rcases result with (_|fn|_)|_|_ <;> try rfl
      apply require
      intro _
      rfl
    | _ => rfl
  | brand id =>
    rw [expression,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v <;> rfl
  | concat => rfl

def compareWith (a b : Expr) (pred : V → V → Bool) : Code Unit :=
  (expression a).bind fun x =>
  (expression b).bind fun y =>
    insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compareWith a b pred) h = (compare h a b pred).map receipt := by
  rw [compareWith,compare]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expression_effect b t)
  intro y _
  dsimp only
  cases pred x y <;> rfl

end JsProof.Test262.EditScripts.EditFlow
