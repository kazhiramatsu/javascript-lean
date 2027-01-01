import FlowClassCreateExpression
import FlowClassFramed

/-! Allocate a non-null prototype before evaluating the properties
    argument. Then the fresh object and every descriptor operation run
    from the same post-argument heap. -/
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
open Flow.Linear.Framed (save)

def proto (null : Bool) : Code (Option ObjectId) :=
  if null then .done none else (make ordinary).bind fun i => .done (some i)

def prepare (spec : Create) : Code Input :=
  (proto spec.nullProto).bind fun parent =>
  match spec.properties with
  | none => .read fun h => .done ⟨parent,none,h⟩
  | some e =>
    (expression e).bind fun
      | .object id =>
        insist (id != globalId) <| .read fun t => .done ⟨parent,some id,t⟩
      | .primitive .undef => .read fun t => .done ⟨parent,none,t⟩
      | _ => .blocked "unsupported properties argument"

theorem proto_effect (null h) :
    effect (proto null) h = some (if null then (none,h)
      else (some h.nodes.length,(h.allocate ordinary).2)) := by
  cases null <;> rfl

theorem prepared (spec h) :
    effect (prepare spec) h = (arguments h spec).map (save Input.heap) := by
  rw [prepare,sequence,proto_effect,arguments]
  generalize (if spec.nullProto then (none,h)
    else (some h.nodes.length,(h.allocate ordinary).2)) = pair
  rcases pair with ⟨p,t⟩
  cases spec.properties with
  | none => rfl
  | some e =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,expression_effect]
    cases evaluate t e with
    | none => rfl
    | some result =>
      rcases result with ⟨v,w⟩
      cases v with
      | object id =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases id != globalId <;> rfl
      | primitive d => cases d <;> rfl
      | symbol => rfl

def create (a : Input) : Code Answer :=
  Flow.DescriptorEffect.create hooks fire a.prototype a.source

theorem created_effect (a) : effect (create a) a.heap = started a :=
  effect_of_implements (Flow.DescriptorEffect.create_iff (hooks := hooks) dispatch ..) _

theorem trace_iff {a out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (create a) a.heap)
      (Flow.VM.start (.done out) t) ↔
      Creation.Creates hooks a.heap a.prototype a.source (out,t) :=
  Flow.DescriptorEffect.created dispatch

theorem created_state {a out t}
    (ran : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (create a) a.heap)
      (Flow.VM.start (.done out) t)) :
    Creation.Result a.heap a.prototype (out,t) :=
  (trace_iff.mp ran).result stable

end JsProof.Test262.ObjectCreate.CreateFlow
