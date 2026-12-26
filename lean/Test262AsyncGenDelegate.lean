
import Test262AsyncGenOrder

/-!
ECMA-262 (16th edition), §§15.5, 27.6.3.
The internal async generator delegates to one ordinary array. The next
request awaits the result of the adapter. In the non-done branch yield*
uses AsyncGeneratorYield directly. There is no additional Await(value).
An early return must first unwrap the received return completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen

theorem delegate_begin (p : Program) (via : p.delegated = true) :
    let (v,t) := (fresh p).wrap p.items.head?
    ∃ s, launch p = some s ∧ s.phase = .executing ∧ s.stream = .executing ∧
      s.requests = [0] ∧ s.count = 0 ∧ s.remaining = p.items.tail ∧
      s.tasks.queue = [(.unwrap 2 v t.nextObject p.items.isEmpty,.fulfilled v)] ∧
      s.tasks.lookup 2 = some (.pending [.delegate t.nextObject p.items.head? 1]) ∧
      s.tasks.lookup 1 = some (.pending [.receive p.items.head?]) := by
  obtain ⟨form,pat,items,code,obs,inner,outer,delegate⟩ := p
  change delegate = true at via
  subst delegate
  cases items with
  | nil =>
    cases form <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs =>
    cases form <;> cases x <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem delegate_unwrap (p : Program) (s : World) (id result dest : Nat)
    (v : Async.Value) (item : Option Item)
    (pending : s.tasks.lookup id = some (.pending [.delegate result item dest])) :
    ∃ t, handle p s (.unwrap id v result item.isNone,.fulfilled v) = some t ∧
      t.tasks.queue =
        s.tasks.queue ++ [(.delegate result item dest,.fulfilled (.object result))] ∧
      t.count = s.count ∧ t.trace = s.trace ++ [.unwrap] := by
  let r := IteratorResult.mk v item.isNone
  let u := { (s.push .unwrap) with results := (result,r) :: s.results }
  rw [handle]
  have eq : guard (v = v) = (some () : Option Unit) := by simp [guard]
  rw [eq]
  change ∃ t, u.settle id (.fulfilled (.object result)) = some t ∧ _
  have phase : u.tasks.lookup id = some (.pending [.delegate result item dest]) := pending
  unfold World.settle
  rw [Async.State.settle_pending phase _ rfl]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem delegate_publish (s : World) (id : Nat) (item : Option Item) (v : Async.Value)
    (active : s.stream = .executing)
    (waiting : s.tasks.lookup id = some (.pending [.receive item])) :
    ∃ t, s.publish id ⟨v,item.isNone⟩ = some t ∧
      t.stream = (if item.isNone then .completed else .suspendedYield) ∧
      t.tasks.queue = s.tasks.queue ++ [(.receive item,.fulfilled (.object s.nextObject))] ∧
      t.results = (s.nextObject,⟨v,item.isNone⟩) :: s.results ∧ t.count = s.count := by
  let stage := if item.isNone then Stream.completed else .suspendedYield
  let a := { (s.push (.publish item.isNone)) with stream := stage }
  let b := a.iterResult v item.isNone
  unfold World.publish
  have allowed : guard (s.stream = .executing) = (some () : Option Unit) := by
    simp [active,guard]
  rw [allowed]
  change ∃ t, b.settle id (.fulfilled (.object s.nextObject)) = some t ∧ _
  have ready : b.tasks.lookup id = some (.pending [.receive item]) := waiting
  unfold World.settle
  rw [Async.State.settle_pending ready _ rfl]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem delegate_close_begin (s : World) (reason : Option Fault)
    (yielded : s.stream = .suspendedYield) :
    ∃ t, s.close reason = some t ∧ t.stream = .returning ∧ t.phase = .closing ∧
      t.tasks.queue = s.tasks.queue ++ [(.returnValue s.tasks.fresh,Async.unitResult)] ∧
      t.tasks.lookup s.tasks.fresh = some (.pending [.delegateClosed reason]) ∧
      t.count = s.count ∧ t.requests = s.requests := by
  let t := { (s.push (.close reason)) with phase := Phase.closing, stream := Stream.returning }
  let id := t.tasks.fresh
  let a := t.alloc.alloc
  let b := { a with tasks := a.tasks.notify (id+1) [] Async.unitResult }
  let c := { b with tasks := { b.tasks with
    queue := b.tasks.queue ++ [(Tag.returnValue id,Async.unitResult)]
    unhandled := b.tasks.unhandled.erase (id+1) } }
  have fresh : a.tasks.lookup (id+1) = some (.pending []) := t.alloc.tasks.allocated
  have held : a.tasks.lookup id = some (.pending []) :=
    (t.alloc.tasks.alloc_preserves id (Nat.lt_succ_self id)).trans t.tasks.allocated
  have settled : a.settle (id+1) Async.unitResult = some b := by
    unfold World.settle
    rw [Async.State.settle_pending fresh _ rfl]
    rfl
  have notified : b.subscribe (id+1) (.returnValue id) = some c := by
    have ready : b.tasks.lookup (id+1) = some (.settled Async.unitResult) := a.tasks.put_here _ _
    unfold World.subscribe
    rw [Async.State.subscribe_settled ready]
    rfl
  have pending : c.tasks.lookup id = some (.pending []) :=
    (a.tasks.notify_preserves (id+1) id [] Async.unitResult (Nat.succ_ne_self _)).trans held
  rw [World.close,yielded]
  change ∃ u, t.alloc.alloc.settle (id+1) Async.unitResult >>= (fun w =>
    w.subscribe (id+1) (.returnValue id) >>= (fun z => z.subscribe id (.delegateClosed reason)))
    = some u ∧ _
  rw [settled]
  change ∃ u, (b.subscribe (id+1) (.returnValue id) >>= (fun z =>
    z.subscribe id (.delegateClosed reason))) = some u ∧ _
  rw [notified]
  change ∃ u, c.subscribe id (.delegateClosed reason) = some u ∧ _
  unfold World.subscribe
  rw [Async.State.subscribe_pending pending]
  refine ⟨_,rfl,rfl,rfl,?_,c.tasks.put_here _ _,rfl,rfl⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]
  rfl

theorem delegate_close_restores (p : Program) (s : World) (id : Nat) (reason : Option Fault)
    (finished : s.stream = .completed) (closing : s.phase = .closing)
    (r : s.result id = some ⟨Async.undef,true⟩) :
    handle p s (.delegateClosed reason,.fulfilled (.object id)) =
      (s.push .closed).finish p.form reason := by
  rw [handle]
  have ok : guard (s.stream = .completed ∧ s.phase = .closing) = (some () : Option Unit) := by
    simp [finished,closing,guard]
  rw [ok,r]
  rfl

theorem Accepted.stream_done {s : World} (h : Accepted s) :
    s.stream = .direct ∨ s.stream = .completed := by
  have done := h.2.2.2.1
  cases stage : s.stream <;> rw [stage] at done <;> simp [Stream.stopped] at done ⊢

end JsProof.Test262.AsyncGen
