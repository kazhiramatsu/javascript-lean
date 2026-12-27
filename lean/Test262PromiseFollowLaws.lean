import Test262PromiseFollowInvoke

/-!
A single static call selects the corresponding closure. Its effects occur after the checked constructor prefix. Throwing propagates one fresh error and leaves the native promise, if present, pending with no schedule change.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
open Objects (ObjectId Heap)
open GeneratorMeta (objectProto key num)

theorem constructor_frame (h : World) (x : Input) :
    let s := setup h x
    s.parameters = [.object s.executor] ∧ s.receiver ≠ s.executor ∧
    PromiseCallable.Resident s.world s.executor .executor := by
  let input := x.eval h
  let base := input.world.fresh .plain {prototype := some objectProto}
  let e := PromiseCallable.create base.2 .executor
  let ne : e.1 ≠ e.2.heap.nodes.length :=
    Nat.ne_of_lt (Heap.node_lt (PromiseCallable.created base.2 .executor).own)
  refine ⟨rfl,Ne.symm ne,?_,?_⟩
  · change GeneratorMeta.slot e.1 ((e.2.heap.nodes.length,.plain)::e.2.slots) = .builtIn
    rw [GeneratorMeta.slot,ite_eq_right ne]
    exact (PromiseCallable.created base.2 .executor).role
  · exact Heap.allocate_preserves (PromiseCallable.created base.2 .executor).own _

theorem Apply.ledger {r c call t} (run : Apply r c call t) : t.memory = r.memory := by
  cases run <;> rfl

theorem Apply.effects {r c call t} (run : Apply r c call t) :
    t.count = (if call.body.ticks then c+1 else c) ∧
    (if call.body = .fail then
       ∃ err, t.answer = .throwValue (.object err) ∧ r.world.heap.node err = none ∧
         t.world.heap.node err = some {prototype := some objectProto}
     else t.answer = .normal (.object r.object)) := by
  cases run with
  | skip _ b => rw [b]; exact ⟨rfl,rfl⟩
  | increment _ b => rw [b]; exact ⟨rfl,rfl⟩
  | record _ b => rw [b]; exact ⟨rfl,rfl⟩
  | fail _ b =>
    rw [b,ite_eq_left rfl]
    exact ⟨rfl,_,rfl,r.world.heap.allocate_fresh {prototype := some objectProto},
      r.world.heap.node_allocate {prototype := some objectProto}⟩

variable {strict : Bool} {s : Setup} {m : Memory} {c : Nat} {f : Factory}
  {op : Method} {o : Outcome}

theorem Runs.unique {other} (left : Runs strict s m c f op o) (right : Runs strict s m c f op other) :
    o = other := Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

theorem Runs.dispatch (run : Runs strict s m c f op o) :
    o.call.site = op ∧ o.call.arguments = [s.argument] ∧
    o.call.body = f.callbacks.select op ∧
    o.call.receiver = (f.callbacks.select op).binding strict := by
  rw [← run.dispatched,← run.provided.result,select,ready_callbacks]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Runs.saved_value {tick directive : Bool} (run : Runs strict s m c f op o)
    (saves : f.callbacks.select op = .record tick directive) :
    ∃ id, o.result.args = some id ∧
      o.result.receiver = some (PromiseBirth.thisBinding (strict || directive)) ∧
      o.result.world.heap.node id = some (argsObject s.argument) ∧
      (argsObject s.argument).own (key "0") = some (.fresh s.argument) ∧
      (argsObject s.argument).own (key "length") = some (.data (num 1) true false true) := by
  have dispatched := run.dispatch
  have body : o.call.body = .record tick directive := dispatched.2.2.1.trans saves
  have receiver := dispatched.2.2.2
  rw [saves] at receiver
  have step := apply_iff.mpr run.called
  rw [invoke,dispatched.2.1,body,receiver] at step
  have eq : saved o.constructor c (PromiseBirth.thisBinding (strict || directive)) s.argument tick =
      o.result := Option.some.inj step
  rw [← eq]
  exact ⟨_,rfl,rfl,o.constructor.world.heap.node_allocate _,rfl,rfl⟩

theorem Runs.wrapper {fs : Callbacks} (run : Runs strict s m c (.wrapper fs) op o) :
    let p := PromiseSurface.allocate s.world m
    o.constructor.native = some p ∧ o.constructor.object = p.promise ∧
    o.result.memory = m.allocate ∧
    o.result.memory.tasks.lookup m.tasks.fresh = some (.pending []) ∧
    o.result.memory.claimed = m.claimed ∧ o.result.memory.tasks.queue = m.tasks.queue ∧
    o.result.memory.tasks.unhandled = m.tasks.unhandled := by
  rw [run.called.ledger,← run.provided.result]
  exact ⟨rfl,rfl,rfl,m.tasks.allocated,rfl,rfl,rfl⟩

theorem Runs.direct {d n} (run : Runs strict s m c (.direct d n) op o) :
    c = n ∧ o.constructor.native = none ∧ o.constructor.object = s.receiver ∧
    o.result.memory = m ∧
    o.result.count = (if op = .resolve then c+1 else c) := by
  have counter := run.called.effects.1
  rw [run.dispatch.2.2.1] at counter
  rw [run.called.ledger,← run.provided.result]
  refine ⟨run.provided.before _ rfl,rfl,rfl,rfl,?_⟩
  cases op <;> exact counter

theorem Runs.omitted {h : World} (run : Runs strict (setup h .absent) m c f op o) :
    o.call.arguments = [.undef] := run.dispatch.2.1

end JsProof.Test262.PromiseFollow
