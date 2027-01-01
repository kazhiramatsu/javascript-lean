import FlowClassLineageCall

/-! The optional NewTarget expression runs after the argument
    list. Its writes precede all target checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def replacement : Option Operand → Code (Option V)
  | none => .done none
  | some v => (input v).bind fun x => .done (some x)

theorem replacement_effect (other h) :
    effect (replacement other) h = overrideValue h other := by
  cases other with
  | none => rfl
  | some v =>
    rw [replacement,sequence,input_effect,overrideValue]
    cases operand h v with
    | none => rfl
    | some p => cases p; rfl

def enter (kind : Invocation) (fn : V) (vs : List V) : Code Answer :=
  match kind with
  | .call => invokeBody fn vs
  | .direct => build fn none vs
  | .reflect other =>
    (replacement other).bind fun alternate =>
    (build fn alternate vs).bind fun r =>
    report (.reflected fn alternate r) r

theorem enter_effect (kind fn vs h) : effect (enter kind fn vs) h = invoke h kind fn vs := by
  cases kind with
  | direct => exact build_effect fn none vs h
  | call => exact invoke_body fn vs h
  | reflect other =>
    rw [enter,sequence,replacement_effect,invoke]
    cases overrideValue h other with
    | none => rfl
    | some pair =>
      rcases pair with ⟨alternate,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,build_effect]
      cases construct t fn alternate vs with
      | none => rfl
      | some p => cases p; rfl

def through (call : Bool) (v : V) : Code Unit :=
  if call then .done () else ensure v

theorem through_effect (call v h) :
    effect (through call v) h =
      (guard (call || available h v) : Option Unit).map fun a => (a,h) := by
  cases call with
  | false => exact ensure_effect v h
  | true => rfl

def contains (call : Bool) (v : V) (x : Operand) : Code Answer :=
  (through call v).bind fun _ =>
  (input x).bind fun a => member v a

theorem contains_effect (call v x h) : effect (contains call v x) h =
    (do
      guard (call || available h v)
      let (a,t) ← operand h x
      membership t v a) := by
  rw [contains,sequence,through_effect]
  cases (call || available h v) with
  | false => rfl
  | true =>
    rw [show (guard true : Option Unit) = some () from rfl]
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,input_effect]
    cases operand h x with
    | none => rfl
    | some p => cases p; exact member_effect ..

end JsProof.Test262.ObjectLineage.LineageFlow
