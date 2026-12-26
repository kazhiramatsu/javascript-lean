
import Test262AsyncGen

/- Laws independent of the concrete Test262 bodies. The outer generator
   has no yields. Its queue may still contain any finite number of next
   requests waiting while for-await or AsyncIteratorClose is suspended. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncGen
open Async (Outcome)

theorem creation (p : Program) (gen : p.form = .generator) (direct : p.delegated = false) :
    (fresh p).phase = .suspendedStart ∧ (fresh p).requests = [] ∧
    (fresh p).count = 0 ∧ (fresh p).remaining = p.items ∧
    (fresh p).tasks.queue = [] ∧ (fresh p).trace = [.create] := by
  unfold fresh
  rw [gen,direct]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem request_waiting (s : World) (busy : s.phase = .executing ∨ s.phase = .closing) :
    ∃ t, request .generator s = some t ∧ t.requests = s.requests ++ [s.tasks.fresh] ∧
      t.tasks.queue = s.tasks.queue ∧ t.count = s.count ∧ t.remaining = s.remaining ∧
      t.phase = s.phase ∧ t.tasks.lookup s.tasks.fresh = some (.pending []) := by
  unfold request
  rcases busy with h|h <;> rw [h] <;>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,h,s.tasks.allocated⟩

theorem World.settle_trace {s t : World} {id : Nat} {r : Outcome}
    (h : s.settle id r = some t) : t.trace = s.trace := by
  unfold settle at h
  cases result : s.tasks.settle id r with
  | none => rw [result] at h; cases h
  | some tasks => rw [result] at h; cases h; rfl

theorem World.reply_trace {s t : World} {form : Form} {id : Nat} {reason : Option Fault}
    (h : s.reply form id reason = some t) :
    t.trace = s.trace ++ [.reply id reason] := by
  cases reason with
  | some e =>
    rw [reply,reject] at h
    exact settle_trace h
  | none =>
    cases form <;> rw [reply] at h <;> exact settle_trace h

theorem World.requests_fifo {s t : World} {ids : List Nat}
    (h : s.drainRequests ids = some t) :
    t.phase = .completed ∧ t.requests = [] ∧
      t.trace = s.trace ++ ids.map (fun id => Event.reply id none) := by
  induction ids generalizing s with
  | nil =>
    rw [drainRequests] at h
    cases h
    exact ⟨rfl,rfl,(List.append_nil _).symm⟩
  | cons id rest ih =>
    rw [drainRequests] at h
    cases r : ({ s with requests := rest }).reply .generator id none with
    | none => rw [r] at h; cases h
    | some u =>
      rw [r] at h
      obtain ⟨done,empty,tr⟩ := ih h
      refine ⟨done,empty,?_⟩
      rw [tr,reply_trace r,List.append_assoc]
      rfl

theorem World.finish_fifo {s t : World} {id : Nat} {rest : List Nat} {reason : Option Fault}
    (ids : s.requests = id :: rest) (run : s.finish .generator reason = some t) :
    t.phase = .completed ∧ t.requests = [] ∧
      t.trace = s.trace ++ [.reply id reason] ++ rest.map (fun i => Event.reply i none) := by
  let u := { s with phase := Phase.draining, requests := rest }
  unfold finish at run
  rw [ids] at run
  change (u.reply .generator id reason >>= fun v => v.drainRequests rest) = _ at run
  cases r : u.reply .generator id reason with
  | none => rw [r] at run; cases run
  | some v =>
    rw [r] at run
    obtain ⟨done,empty,tr⟩ := requests_fifo (s := v) (ids := rest) run
    refine ⟨done,empty,?_⟩
    rw [tr,reply_trace r]

theorem pull_begin (p : Program) (direct : p.delegated = false) :
    let (v,t) := (fresh p).wrap p.items.head?
    ∃ s, launch p = some s ∧ s.phase = .executing ∧ s.requests = [0] ∧
      s.count = 0 ∧ s.remaining = p.items.tail ∧
      s.tasks.queue = [(.unwrap 1 v t.nextObject p.items.isEmpty,.fulfilled v)] ∧
      s.tasks.lookup 1 = some (.pending [.resume t.nextObject p.items.head?]) := by
  obtain ⟨form,pat,items,code,obs,inner,outer,delegate⟩ := p
  change delegate = false at direct
  subst delegate
  cases items with
  | nil =>
    cases form <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons x xs =>
    cases form <;> cases x <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unwrap_only (p : Program) (s : World) (id result : Nat)
    (v : Async.Value) (item : Option Item)
    (pending : s.tasks.lookup id = some (.pending [.resume result item])) :
    ∃ t, handle p s (.unwrap id v result item.isNone,.fulfilled v) = some t ∧
      t.tasks.queue =
        s.tasks.queue ++ [(.resume result item,.fulfilled (.object result))] ∧
      t.count = s.count ∧ t.trace = s.trace ++ [.unwrap] := by
  let r := IteratorResult.mk v item.isNone
  let u := { (s.push .unwrap) with results := (result,r) :: s.results }
  rw [handle]
  have eq : guard (v = v) = (some () : Option Unit) := by simp [guard]
  rw [eq]
  change ∃ t, u.settle id (.fulfilled (.object result)) = some t ∧ _
  have phase : u.tasks.lookup id = some (.pending [.resume result item]) := pending
  unfold World.settle
  rw [Async.State.settle_pending phase _ rfl]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem close_await (s : World) (reason : Option Fault) :
    ∃ t, s.closeArray reason = some t ∧ t.phase = .closing ∧
      t.requests = s.requests ∧ t.count = s.count ∧
      t.tasks.queue = s.tasks.queue ++ [(.closed s.nextObject reason,
        .fulfilled (.object s.nextObject))] ∧ t.trace = s.trace ++ [.close reason] := by
  let a := { (s.push (.close reason)) with phase := Phase.closing }
  let id := a.tasks.fresh
  let v := a.nextObject
  let r := Outcome.fulfilled (.object v)
  let b := (a.iterResult Async.undef true).alloc
  let u := { b with tasks := b.tasks.notify id [] r }
  have settled : b.settle id r = some u := by
    have fresh : b.tasks.lookup id = some (.pending []) := s.tasks.allocated
    unfold World.settle
    rw [Async.State.settle_pending fresh r rfl]
    rfl
  have ready : u.tasks.lookup id = some (.settled r) := b.tasks.put_here _ _
  change ∃ t, (b.settle id r >>= fun w => w.subscribe id (.closed v reason)) = some t ∧ _
  rw [settled]
  change ∃ t, u.subscribe id (.closed v reason) = some t ∧ _
  unfold World.subscribe
  rw [Async.State.subscribe_settled ready]
  refine ⟨_,rfl,rfl,rfl,rfl,?_,rfl⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]
  rfl

theorem close_restores (p : Program) (s : World) (id : Nat) (reason : Option Fault)
    (closing : s.phase = .closing) (r : s.result id = some ⟨Async.undef,true⟩) :
    handle p s (.closed id reason,.fulfilled (.object id)) =
      (s.push .closed).finish p.form reason := by
  rw [handle]
  have ok : guard (id = id ∧ s.phase = .closing) = (some () : Option Unit) := by
    simp [closing,guard]
  rw [ok,r]
  rfl

theorem failed_binding (p : Program) (s : World) (v : Item) (e : Fault) (env : Env)
    (failed : destructure 64 p.pattern v { cursor := s.cursor } = some (.abrupt e env)) :
    consume p s (some v) = ({ s with cursor := env.cursor }).close (some e) := by
  rw [consume,failed]
  rfl

theorem generator_next_done {s : World} {id : Nat} {ks : List Tag}
    (waiting : s.tasks.lookup id = some (.pending ks)) :
    ∃ t, s.reply .generator id none = some t ∧
      t.tasks.lookup id = some (.settled (.fulfilled (.object s.nextObject))) ∧
      t.results = (s.nextObject,⟨Async.undef,true⟩) :: s.results ∧
      t.tasks.queue =
        s.tasks.queue ++ Async.jobs ks (.fulfilled (.object s.nextObject)) := by
  let b := (s.push (.reply id none)).iterResult Async.undef true
  let r := Outcome.fulfilled (.object s.nextObject)
  change ∃ t, b.settle id r = some t ∧ _
  have ready : b.tasks.lookup id = some (.pending ks) := waiting
  unfold World.settle
  rw [Async.State.settle_pending ready _ rfl]
  exact ⟨_,rfl,b.tasks.put_here _ _,rfl,rfl⟩

theorem generator_throws {s : World} {id : Nat} {ks : List Tag}
    (waiting : s.tasks.lookup id = some (.pending ks)) (e : Fault) :
    ∃ t reason, s.reply .generator id (some e) = some t ∧
      t.tasks.lookup id = some (.settled (.rejected reason)) ∧
      t.faults = (s.nextObject,e) :: s.faults ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks (.rejected reason) := by
  let b := { (s.push (.reply id (some e))) with
    nextObject := s.nextObject+1, faults := (s.nextObject,e) :: s.faults }
  let v := if e == .testError then Async.Value.testError s.nextObject else .object s.nextObject
  change ∃ t reason, b.settle id (.rejected v) = some t ∧ _
  have ready : b.tasks.lookup id = some (.pending ks) := waiting
  unfold World.settle
  rw [Async.State.settle_pending ready _ rfl]
  exact ⟨_,v,rfl,b.tasks.put_here _ _,rfl,rfl⟩

theorem end_no_close (p : Program) (s : World) : consume p s none = s.finish p.form none := rfl

end JsProof.Test262.AsyncGen
