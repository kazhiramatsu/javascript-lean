import FlowClassTagTrap

/-! Allocate prototype objects after their functions. The empty
    Promise executor observes a pair of fresh resolving functions and
    the promise identity that was allocated before them. -/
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

def freshObject (n : Native) : Code V :=
  create {prototype := some n.prototype} (.native n)

def functionObject (kind : Lambda) : Code V :=
  .read fun h =>
  let i := h.nodes.length
  let blank := ObjectBox.functionObject 0
  match kind with
  | .ordinary =>
    let fn := blank.put (key "prototype") (.data (.object (i+1)) true false false)
    (create fn (.lambda kind)).bind fun v =>
    (create (ordinary.put (key "constructor") (methodLink i))).bind fun _ =>
    .done v
  | .generator =>
    let fn := ({blank with prototype := some generatorBase} : Object).put (key "prototype")
      (.data (.object (i+1)) true false false)
    (create fn (.lambda kind)).bind fun v =>
    (create {prototype := some generatorInstance}).bind fun _ =>
    .done v
  | .asyncFn => create {blank with prototype := some asyncBase} (.lambda kind)
  | .arrow => create blank (.lambda kind)
  | .parameter _ => create (ObjectBox.functionObject 1) (.lambda kind)

theorem function_effect (kind h) :
    effect (functionObject kind) h = some (lambda h kind) := by cases kind <;> rfl

def promise (fn : ObjectId) : Code V :=
  .read fun h =>
  insist (decide (shape h fn = .lambda .ordinary)) <|
  (freshObject .promise).bind fun v =>
  (create (ObjectBox.functionObject 1) .action).bind fun accept =>
  (create (ObjectBox.functionObject 1) .action).bind fun reject =>
  (note (.callback fn .undef [accept,reject])).bind fun _ =>
  (note (.executor fn h.nodes.length)).bind fun _ =>
  .done v

theorem promise_effect (fn h) : effect (promise fn) h = emptyPromise h fn := by
  rw [promise,effect,emptyPromise]
  cases decide (shape h fn = .lambda .ordinary) <;> rfl

def basic (newTarget : Bool) (n : Native) (input : Option V) : Code V :=
  fetch (primitive n input) fun v => if newTarget then object .valueOf v else .done v

theorem basic_effect (newTarget n input h) : effect (basic newTarget n input) h =
    (do
      let v ← primitive n input
      if newTarget then return ← objectCall h .valueOf v
      return (v,h)) := by
  rw [basic]
  cases primitive n input with
  | none => rfl
  | some v =>
    cases newTarget with
    | true => exact object_effect _ _ _
    | false => rfl

def symbol : Option V → Code V
  | none | some (.primitive (.text _)) =>
    emit fun h => (.symbol h.extra.nextSymbol,
      {h with extra := {h.extra with nextSymbol := h.extra.nextSymbol+1}})
  | _ => .blocked "unsupported symbol description"

def integer : Option V → Code V
  | some (.primitive (.big z)) => .done (.primitive (.big z))
  | some v => insist (decide (v = num 0)) (.done (.primitive (.big 0)))
  | none => .blocked "missing BigInt input"

def build (newTarget : Bool) (n : Native) (input : Option V) : Code V :=
  match n with
  | .object => object (if newTarget then .construct else .call) (input.getD .undef)
  | .boolean | .number | .string => basic newTarget n input
  | .symbol => insist (!newTarget) (symbol input)
  | .bigint => insist (!newTarget) (integer input)
  | .array | .regexp | .error => insist input.isNone (freshObject n)
  | .function => insist input.isNone (functionObject .ordinary)
  | .date => insist (newTarget && decide (input = some (num 0))) (freshObject n)
  | .map | .set | .weakMap | .weakSet =>
    insist (newTarget && input.isNone) (freshObject n)
  | .promise => insist newTarget <|
    match input with
    | some (.object fn) => promise fn
    | _ => .blocked "unsupported Promise executor"

theorem built (newTarget n input h) :
    effect (build newTarget n input) h = construct h newTarget n input := by
  cases n with
  | object => exact object_effect _ _ _
  | boolean | number | string => exact basic_effect _ _ _ _
  | symbol =>
    cases newTarget with
    | true => rfl
    | false =>
      cases input with
      | none => rfl
      | some v =>
        cases v with
        | primitive p => cases p <;> rfl
        | _ => rfl
  | bigint =>
    cases newTarget with
    | true => rfl
    | false =>
      cases input with
      | none => rfl
      | some v =>
        have other (x : V) :
            effect (insist (decide (x = num 0)) (.done (.primitive (.big 0) : V))) h =
            (do guard (decide (x = num 0)); return (.primitive (.big 0),h)) := by
          cases decide (x = num 0) <;> rfl
        cases v with
        | primitive p => cases p <;> first | rfl | exact other _
        | _ => rfl
  | array | regexp | error | function =>
    dsimp only [build,construct]
    cases input.isNone <;> rfl
  | map | set | weakMap | weakSet =>
    dsimp only [build,construct]
    cases newTarget && input.isNone <;> rfl
  | date =>
    dsimp only [build,construct]
    cases newTarget && decide (input = some (num 0)) <;> rfl
  | promise =>
    cases newTarget with
    | false => rfl
    | true =>
      cases input with
      | none => rfl
      | some v =>
        cases v with
        | object fn => exact promise_effect fn h
        | _ => rfl

end JsProof.Test262.ObjectTag.TagFlow
