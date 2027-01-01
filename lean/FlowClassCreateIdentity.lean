import FlowClassCreateAllocation
import FlowClassLineage
import FlowClassInspect

/-! Probe the receiver before storing a callback result. A prototype
    test follows the actual ordinary chain. The increment returns the old
    value and leaves the newly rounded number in the local binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectCreate.CreateFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def identity (receiver : V) : Identity → Code Bool
  | .same base => .read fun h =>
    fetch (resolve h.extra base) fun v => .done (ObjectBox.strict receiver v)
  | .arguments =>
    match receiver with
    | .object i => .read fun h => .done (h.extra.arguments.contains i)
    | _ => .blocked "missing arguments receiver"
  | .inherits ctor =>
    match receiver with
    | .object i => fetch (builtinPrototype ctor) (Flow.PrototypeGraph.contains i)
    | _ => .blocked "missing receiver"

theorem identity_effect (receiver test h) :
    Reads h (identity receiver test) (test.test h receiver) := by
  cases test with
  | same b =>
    unfold Reads
    rw [identity,effect,Identity.test]
    cases resolve h.extra b <;> rfl
  | arguments => cases receiver <;> rfl
  | inherits ctor =>
    cases receiver with
    | object i =>
      rw [identity,Identity.test]
      apply Reads.fetch
      exact fun j => Flow.PrototypeGraph.contains_effect i j h
    | _ => rfl

def increment (s : State) (dest : String) : Code (V × State) :=
  fetch (s.lookup dest) fun
    | .primitive (.number n) =>
      let old : V := .primitive (.number n)
      fetch (ObjectBox.plus old (num 1)) fun next =>
        .done (old,s.put dest next)
    | _ => .blocked "expected a numeric counter"

theorem increment_effect (s dest h) :
    Reads h (increment s dest) (postInc s dest) := by
  rw [increment,postInc]
  apply Reads.fetch
  intro v
  cases v with
  | primitive p =>
    cases p with
    | number =>
      dsimp only
      apply Reads.fetch
      exact fun _ => rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.ObjectCreate.CreateFlow
