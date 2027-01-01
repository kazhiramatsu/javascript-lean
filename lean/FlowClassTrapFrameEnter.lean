import FlowClassTrapFrameSlot

/-! Allocate fresh descriptor and argument objects before binding the
    trap parameters. The callback uses the handler identity as this. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def tail : Operation → Code (List V)
  | .read k i => .done [fromKey k,.object i]
  | .write k v i => .done [fromKey k,v,.object i]
  | .own k | .has k | .remove k => .done [fromKey k]
  | .define k d =>
    (fresh (descriptorObject d)).bind fun i => .done [fromKey k,.object i]
  | .reparent b => .done [.object b]
  | .apply ctx vs =>
    (array vs.length vs).bind fun i => .done [ctx,.object i]
  | .construct vs ctor =>
    (array vs.length vs).bind fun i => .done [.object i,.object ctor]
  | .keys _ | .proto | .extensible | .prevent => .done []

theorem tail_effect (op s) : effect (tail op) s = some (op.tail s) := by
  cases op <;> rfl

def hoisted (env : Env) : List Inner → Code Env
  | [] => .done env
  | .bind x _ :: rest => fetch (bind env x .undef) fun t => hoisted t rest
  | _::rest => hoisted env rest

theorem hoisted_read (env items s) : Reads s (hoisted env items) (hoist env items) := by
  induction items generalizing env with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | bind =>
      rw [hoisted,hoist]
      apply Reads.fetch
      exact ih
    | _ => exact ih env

def frame (trap : Trap) (op : Operation) : Code Frame :=
  .read fun s => (tail op).bind fun xs =>
  .read fun t => (hoisted (bindParams trap.params (.object s.target :: xs)) trap.work).bind fun env =>
  .done ⟨t,some (.object t.handler),env⟩

theorem frame_effect (trap op s) :
    effect (frame trap op) s =
      (op.frame ⟨trap,s⟩).map (Flow.Linear.Framed.save Frame.store) := by
  rw [frame,effect,sequence,tail_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [effect,sequence,hoisted_read,Operation.frame,enter,Operation.arguments]
  cases hoist (bindParams trap.params (.object s.target :: (op.tail s).1)) trap.work <;> rfl

theorem fresh_apply {s : StoreState} {ctx vs xs t}
    (ok : Flow.Runs machine (tail (.apply ctx vs)) s xs t) :
    xs = [ctx,.object s.heap.nodes.length] ∧ s.heap.node s.heap.nodes.length = none ∧
      t.heap.node s.heap.nodes.length = some (arrayObject vs.length vs) := by
  rw [Flow.Linear.runs_iff,tail_effect] at ok
  cases ok
  exact ⟨rfl,argument_array_fresh s ctx vs⟩

theorem fresh_define {s : StoreState} {k d xs t}
    (ok : Flow.Runs machine (tail (.define k d)) s xs t) :
    xs = [fromKey k,.object s.heap.nodes.length] ∧ s.heap.node s.heap.nodes.length = none ∧
      t.heap.node s.heap.nodes.length = some (descriptorObject d) := by
  rw [Flow.Linear.runs_iff,tail_effect] at ok
  cases ok
  exact ⟨rfl,descriptor_fresh s k d⟩

end JsProof.Test262.ProxyCall.TrapFlow
