import Test262UsingOrderStart

/-!
Run a callback under assert.throws or await assert.throwsAsync. Its caller observes rejection only after the resource list has been consumed. In the async case register the helper reactions in the suspended callback's original FIFO before running any jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingThrow
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket Saved)
open ResourceQueue (Task promise)


structure Work where
  env : Env
  items : List Ticket
  prior : Saved
  heap : World

def Work.cursor (w : Work) : Resources.Cursor :=
  ⟨w.items.map Ticket.entry,w.prior,false,false⟩

def expectSync (ctor : ObjectId) (w : Work) : Option World := do
  let (.error (.object e),h) ← UsingRun.dispose w.env .sync w.items w.prior w.heap | none
  guard (ResourceStack.load .sync h e "constructor" = some (.object ctor))
  return h

def Synchronous (ctor : ObjectId) (w : Work) (h : World) : Prop :=
  ∃ e, Resources.Drained 39 (ResourceEffect.sync w.env) (w.items.map Ticket.entry)
    w.prior w.heap (.error (.object e),h) ∧
    ResourceStack.Reads .sync h e "constructor" (.object ctor)

theorem synchronous {ctor w h} (ok : expectSync ctor w = some h) : Synchronous ctor w h := by
  obtain ⟨⟨r,t⟩,go,rest⟩ := unpack ok
  cases r with
  | ok => cases rest
  | error v =>
    cases v <;> try cases rest; done
    obtain ⟨_,found,last⟩ := unpack rest
    cases last
    exact ⟨_,(UsingRun.disposed go).synchronous rfl,ResourceStack.load_iff.mp (gate.mp found)⟩

/-- The first call has suspended before the helper subscribes. When a second
    call exists, its promise is created by the first disposal reaction. -/
def schedule (ctor outer : Nat) (more : Bool) : List Task :=
  [.dispose (outer+1),.adopt (outer+5) outer] ++
  (if more then [Task.dispose (outer+1)] else []) ++
  [.forward (outer+3) (outer+4),.checkType ctor (outer+5),
    .forward outer (outer + if more then 7 else 6),.observe]

def expectAsync (ctor outer : Nat) (w : Work) : Option World := do
  let m ← ResourceEffect.Jobs.advance w.env (outer+1) 4 w.cursor {world:=w.heap}
  let q ← ResourceEffect.Jobs.listen m.queue ctor outer (outer+1)
  let s ← ResourceEffect.Jobs.drain w.env 12 {m with queue:=q}
  guard (s.executed = schedule ctor outer (w.items.length == 2))
  guard (s.finished = some ResourcePromise.success)
  return s.world

def Asynchronous (ctor outer : Nat) (w : Work) (h : World) : Prop :=
  ∃ m q s, ResourceEffect.Jobs.Segment w.env (outer+1) w.cursor {world:=w.heap} m ∧
    ResourceEffect.Jobs.listen m.queue ctor outer (outer+1) = some q ∧
    ResourceEffect.Jobs.Trace w.env {m with queue:=q} s ∧
    s.executed = schedule ctor outer (w.items.length == 2) ∧
    s.finished = some ResourcePromise.success ∧ s.world = h

theorem asynchronous {ctor outer w h} (ok : expectAsync ctor outer w = some h) :
    Asynchronous ctor outer w h := by
  obtain ⟨m,run,rest⟩ := unpack ok
  obtain ⟨q,seen,rest⟩ := unpack rest
  obtain ⟨s,trace,rest⟩ := unpack rest
  obtain ⟨_,order,rest⟩ := unpack rest
  obtain ⟨_,test,last⟩ := unpack rest
  cases last
  exact ⟨m,q,s,ResourceEffect.Jobs.segment run,seen,ResourceEffect.Jobs.drained trace,gate.mp order,gate.mp test,rfl⟩

def allocate (a : Bool) (f : Frame) : Frame :=
  if a then
    let (_,s) := promise {world:=f.heap}
    let (_,t) := promise s
    {f with heap:=t.world}
  else f

def outerId (f : Frame) := f.heap.extra.store.jobs.fresh

def trial (a : Bool) (ctor : ObjectId) (prepare : Frame → Option Work) (f : Frame) :
    Option World := do
  let w ← prepare (allocate a f)
  if a then expectAsync ctor (outerId f) w else expectSync ctor w

def Observed (a : Bool) (ctor : ObjectId) (f : Frame) (w : Work) (h : World) : Prop :=
  if a then Asynchronous ctor (outerId f) w h else Synchronous ctor w h

theorem observed {a ctor prepare f h} (ok : trial a ctor prepare f = some h) :
    ∃ w, prepare (allocate a f) = some w ∧ Observed a ctor f w h := by
  obtain ⟨w,accepted,rest⟩ := unpack ok
  cases a
  · exact ⟨w,accepted,synchronous rest⟩
  · exact ⟨w,accepted,asynchronous rest⟩

end JsProof.Test262.UsingThrow
