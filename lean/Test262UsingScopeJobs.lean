import Test262UsingScopeCell
import Test262ResourceThrows
import Test262Reflexivity

/-!
Resolve the actual fresh realm constructors. Route TDZ faults to the synchronous helper or to the rejection path of assert.throwsAsync. Distinguish its two settlement promises, adoption job and outer asyncTest callback. Model each methodless disposal as Await(undefined) at scope exit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourceStack (Reads load load_iff)
open ResourceQueue (State Task promise settle subscribe thenDo resolved run Drained)
open ResourcePromise (success)

def start : ResourceQueue.State := {world := ResourceStack.initial .async}

/-- Allocation of an actual error instance. ResourceStack projects the
global object and uses distinct locations for TypeError and ReferenceError. -/
def exception (s : ResourceQueue.State) : Nat × ResourceQueue.State :=
  let (e,w) := ResourcePromise.makeError 13 s.world
  (e,{s with world:=w})

def SameRealm (s : ResourceQueue.State) : Prop :=
  let e := (exception s).1
  let t := (exception s).2
  Reads .async s.world 2 "ReferenceError" (.object 21) ∧ s.world.node e = none ∧
    t.world.extra.errorData e = true ∧ t.world.node e = some {prototype:=some 13} ∧
    Reads .async t.world e "constructor" (.object 21) ∧
    load .async t.world e "constructor" ≠ some (.object 20) ∧ t.jobs = s.jobs

def syncHead (p : Program) (s : ResourceQueue.State) : Option ResourceQueue.State := do
  if p.probe.early then
    let e := (exception s).1
    let t := (exception s).2
    let ctor ← load .async s.world 2 "ReferenceError"
    guard (load .async t.world e "constructor" = some ctor)
    return t
  return s

def project (p : Program) (s : ResourceQueue.State) : ResourceQueue.State :=
  if p.probe.early then (exception s).2 else s

theorem caught (p : Program) {s : ResourceQueue.State} (realm : SameRealm s) :
    syncHead p s = some (project p s) := by
  have expected := load_iff.mpr realm.1
  have actual := load_iff.mpr realm.2.2.2.2.1
  unfold syncHead project
  cases p.probe.early
  · rfl
  · rw [expected]
    dsimp only
    rw [actual]; rfl

def rejected (s : ResourceQueue.State) (returnTo : Nat) : Option ResourceQueue.State := do
  let (outer,s) := promise s
  let (output,s) := promise s
  let (err,s) := exception s
  let s ← settle s output (.rejected (.object err))
  let (bridge,s) := promise s
  let (_,s) ← thenDo s output (.forward bridge)
  let (checked,s) ← thenDo s bridge (.checkType 21)
  let s := ResourceReject.enqueue s (.adopt checked outer)
  subscribe s outer (.complete returnTo)

def begin (p : Program) : Option ResourceQueue.State := do
  let (out,s) := promise start
  let s ← if p.probe.abrupt then rejected s out else do
    let t ← syncHead p s
    if p.waits then
      let (id,u) ← resolved t
      subscribe u id (.complete out)
    else settle t out
  subscribe s out .observe

def order (p : Program) : List Task :=
  if p.probe.abrupt then
    [.forward 3 4,.adopt 5 1,.checkType 21 5,.forward 1 6,.complete 0,.observe]
  else if p.waits then [.complete 0,.observe] else [.observe]

def realmAt (p : Program) :=
  let s := (promise start).2
  if !p.harness then start
  else if p.probe.abrupt then (promise (promise s).2).2 else s

private theorem at_realm (s : ResourceQueue.State)
    (global : load .async s.world 2 "ReferenceError" = some (.object 21))
    (localHit : load .async (exception s).2.world (exception s).1 "constructor" =
      some (.object 21))
    (free : s.world.node (exception s).1 = none)
    (marked : (exception s).2.world.extra.errorData (exception s).1 = true)
    (shape : (exception s).2.world.node (exception s).1 = some {prototype:=some 13}) :
    SameRealm s := by
  refine ⟨load_iff.mp global,free,marked,shape,load_iff.mp localHit,?_,rfl⟩
  rw [localHit]; intro h; cases h

private theorem same : SameRealm start :=
  at_realm start (by kernel_rfl) (by kernel_rfl) rfl rfl rfl

def firstPromise := (promise start).2
def callbackPromise := (promise (promise firstPromise).2).2

theorem right_realm (p : Program) : SameRealm (realmAt p) := by
  have first := at_realm firstPromise (by kernel_rfl) (by kernel_rfl) rfl rfl rfl
  have cb := at_realm callbackPromise (by kernel_rfl) (by kernel_rfl) rfl rfl rfl
  unfold realmAt
  cases p.harness
  · exact same
  · cases p.probe.abrupt
    · exact first
    · exact cb

def clean (p : Program) (t : ResourceQueue.State) :=
  decide (t.executed = order p) && decide (t.finished = some success) &&
    t.jobs.queue.isEmpty && t.jobs.unhandled.isEmpty

def verifyJobs (p : Program) : Bool :=
  if p.harness then ((begin p).bind (run (order p).length)).any (clean p)
  else (syncHead p start).isSome

def Reports (p : Program) : Prop :=
  if p.harness then ∃ s t, begin p = some s ∧ Drained s t ∧
    t.executed = order p ∧ t.finished = some success ∧
    t.jobs.queue = [] ∧ t.jobs.unhandled = []
  else syncHead p start = some (project p start)

theorem reported {p : Program} (ok : verifyJobs p = true) : Reports p := by
  unfold verifyJobs at ok
  unfold Reports
  cases h : p.harness
  · exact caught p same
  · rw [h] at ok
    cases a : begin p with
    | none => rw [a] at ok; cases ok
    | some s =>
      rw [a,Option.bind_some] at ok
      cases b : run (order p).length s with
      | none => rw [b] at ok; cases ok
      | some t =>
        rw [b] at ok
        change clean p t = true at ok
        rw [clean,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
            decide_eq_true_eq,decide_eq_true_eq] at ok
        exact ⟨s,t,rfl,ResourceQueue.drained b,ok.1.1.1,ok.1.1.2,
          List.isEmpty_iff.mp ok.1.2,List.isEmpty_iff.mp ok.2⟩

end JsProof.Test262.UsingScope
