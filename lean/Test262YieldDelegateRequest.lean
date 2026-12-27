import Test262YieldDelegateRules
import Test262YieldDelegateHost

/-!
Synchronous GeneratorResume and GeneratorResumeAbrupt. A return or throw in suspended-start bypasses the body. Calls in suspended-yield resume the delegate. A normally exhausted delegate supplies the yield* expression value, distinct from the return value of the generator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

def Memory.materialize (h : Memory) : Fault → V × Memory
  | .user v => (v,h)
  | fault =>
    let (i,t) := h.alloc (.failure fault)
    (.object i,t)

def Memory.finishBody (h : Memory) : Exit → Reply
  | .yield .. => none
  | .normal v => do
    let t ← match h.generator.destination with
      | none => some h
      | some x => h.set x v
    return (.ok .undef,← effects {} t h.generator.normal)
  | .returned v => some (.ok v,h)
  | .abrupt e => do
    match h.generator.recovery with
    | none => return (.error e,h)
    | some (x,es) =>
      let (v,t) := h.materialize e
      return (.ok .undef,← effects {localBinding := some (x,v)} t es)

def Memory.settle (h : Memory) (i : ObjectId) : Response → Response × Memory
  | .ok v =>
    let (obj,t) := (h.bind i (.generator .completed)).result v true
    (.ok obj,t)
  | .error e => (.error e,h.bind i (.generator .completed))

def deliver (i : ObjectId) (r : Receipt Memory) : Reply := do
  match r.outcome with
  | .yield record answer =>
    return (.ok (.object answer),r.state.bind i (.generator (.waiting record)))
  | _ =>
    let (reply,t) ← r.state.finishBody r.outcome
    let t ← effects {} t r.state.generator.cleanup
    return t.settle i reply

inductive Plan where
  | bypass (r : Response)
  | failedSource (e : Fault)
  | delegate (start : Memory) (p : Phase)
  deriving Repr

def Plan.make (h : Memory) (status : Status) (q : Request) : Option Plan := do
  match status with
  | .waiting r => return .delegate h (resume r q)
  | _ =>
    match q.method with
    | .raise => return .bypass (.error (.user q.value))
    | .leave => return .bypass (.ok q.value)
    | .next =>
      match status with
      | .completed => return .bypass (.ok .undef)
      | _ =>
        match ← h.generator.source.acquire h with
        | .error e => return .failedSource e
        | .ok (source,t) => return .delegate t (.method source)

structure Launch where
  iterator : ObjectId
  request : Request
  plan : Plan
  deriving Repr

def Next.prepare (h : Memory) (n : Next) : Option Launch := do
  let i ← h.reference n.iterator
  let .generator status ← h.role i | none
  let sent ← n.sent.eval {} h
  let q : Request := ⟨n.method,sent⟩
  return ⟨i,q,← Plan.make h status q⟩

structure Observation where
  iterator : ObjectId
  request : Request
  outcome : Response
  queries : List Event
  deriving Repr

def note (l : Launch) (events : List Event) (r : Response × Memory) : Observation × Memory :=
  (⟨l.iterator,l.request,r.1,events⟩,r.2)

def Launch.execute (h : Memory) (l : Launch) : Option (Observation × Memory) := do
  match l.plan with
  | .bypass reply => return note l [] (h.settle l.iterator reply)
  | .failedSource e =>
    return note l [] (← deliver l.iterator ⟨.abrupt e,h,[]⟩)
  | .delegate start p =>
    let r ← transact host start p
    return note l r.events (← deliver l.iterator r)

def Next.invoke (h : Memory) (n : Next) : Option (Observation × Memory) := do
  let active ← n.prepare h
  active.execute h

inductive Delivery (h : Memory) (l : Launch) : Observation × Memory → Prop where
  | bypass {reply} : l.plan = .bypass reply →
    Delivery h l (note l [] (h.settle l.iterator reply))
  | failed {e result} : l.plan = .failedSource e →
    deliver l.iterator ⟨.abrupt e,h,[]⟩ = some result → Delivery h l (note l [] result)
  | delegated {start p r result} : l.plan = .delegate start p → Trace host start p r →
    deliver l.iterator r = some result → Delivery h l (note l r.events result)

def Requested (h : Memory) (n : Next) (r : Observation × Memory) : Prop :=
  ∃ l, n.prepare h = some l ∧ Delivery h l r

theorem delivered {h l r} (ok : Launch.execute h l = some r) : Delivery h l r := by
  rw [Launch.execute] at ok
  cases chosen : l.plan with
  | bypass reply =>
    rw [chosen] at ok
    cases ok
    exact .bypass chosen
  | failedSource e =>
    rw [chosen] at ok
    obtain ⟨out,done,ok⟩ := unpack ok
    cases ok
    exact .failed chosen done
  | delegate start p =>
    rw [chosen] at ok
    obtain ⟨receipt,ran,ok⟩ := unpack ok
    obtain ⟨out,done,ok⟩ := unpack ok
    cases ok
    exact .delegated chosen (transact_iff.mp ran) done

theorem requested {h n r} (ok : Next.invoke h n = some r) : Requested h n r := by
  rw [Next.invoke] at ok
  obtain ⟨l,prep,done⟩ := unpack ok
  exact ⟨l,prep,delivered done⟩
end JsProof.Test262.YieldDelegate
