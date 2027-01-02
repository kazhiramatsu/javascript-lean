import FlowKeyedRequestEval

/-!
Both operands of an equality execute left to right. Only a throws
assertion observes an abrupt completion as a passing command. It checks
the newly raised object identity against the post-call state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


def command : Cmd → Plan Unit
  | .bind binding x e => (normal e).bind (declare binding x)
  | .define x b => (closure b).bind (declare .mutableVar x)
  | .effect e => (normal e).bind fun _ => .done ()
  | .same left right =>
    (normal left).bind fun v =>
    (normal right).bind fun w => insist (decide (v = w)) (.done ())
  | .throws k e =>
    (expression e).bind fun result => .read fun t =>
      insist (caught t k result) (.done ())

theorem command_eq (cmd : Cmd) (s : KeyedRequest.State) :
    store (command cmd) s = run s cmd := by
  cases cmd with
  | bind =>
    rw [command,run]; apply store_on (normal_eq ..)
    intro v t; exact declare_eq ..
  | define =>
    rw [command,store_bind,closure_eq,run]
    exact declare_eq ..
  | effect =>
    rw [command,run];apply store_on (normal_eq ..)
    intro v t;rfl
  | same =>
    rw [command,run];apply store_on (normal_eq ..)
    intro v t;apply store_on (normal_eq ..)
    intro w u
    dsimp only
    rw [store_test];rfl
  | throws =>
    rw [command,run];apply store_on (eval_eq ..)
    intro result t
    dsimp only
    rw [store_read,store_test];rfl

theorem command_iff : Trace (command cmd) s () t ↔ Step s t cmd := by
  rw [Trace,store_trace,command_eq,step_iff]

theorem throws_iff {k : Fault} :
    Trace (command (.throws k e)) s () t ↔
      ∃ r, Trace (expression e) s r t ∧ Caught t k r := by
  rw [command_iff,Step]
  exact exists_congr fun _ => and_congr_left fun _ => evaluated.symm

end JsProof.Test262.KeyedRequestComposition
