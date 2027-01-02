import JModelCallbackSegment

/-!
Locate an event by its occurrence, even if an equal event appears
elsewhere. The prefix replays in the callback VM and produces the
actual heap and progress of this tick. Its suffix is either empty after
a stopping tick or starts in the heap returned by an advancing tick.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.CallbackSegment
open Flow Objects.ArrayCallback
open Flow.Callback (prepared_ops view)
variable {S : Type} {q : Loop S} {h t : Objects.Heap S} {s u : Progress} {n m : Nat}
  {step : Tick S} {ev : Event} {out : Trail S} {xs ys : List Event}

def headStep (q : Loop S) (s : Progress) (n : Nat) :=
  Callback.Algorithm.tick (Callback.Profile.hooks q.ops) (view q) s ((view q).index n)

def prior (q : Loop S) (s : Progress) (n : Nat) : Nat → Callback.Profile.Code S Progress
  | 0 => .done s
  | count + 1 => (headStep q s n).bind fun
    | .ok (.more u) => prior q u (n+1) count
    | _ => .blocked "callback scan already stopped"

def Before (q : Loop S) (h : Objects.Heap S) (s : Progress) (n : Nat) (xs : List Event)
    (t : Objects.Heap S) (u : Progress) (m : Nat) :=
  Prefix q h s n t u m ∧ m = n + xs.length ∧
    ∀ log, VM.Trace (Callback.Profile.machine q.ops).expand
      (VM.start (prior q s n xs.length) ⟨h,log⟩)
      (VM.start (.done u) ⟨t,xs.reverse ++ log⟩)

def After (q : Loop S) (m : Nat) (step : Tick S) (ys : List Event) (out : Trail S) :=
  (nextStep step.result = .finish out.result ∧ ys = [] ∧ step.heap = out.heap) ∨
  ∃ p, nextStep step.result = .advance p ∧
    Visits q step.heap p (m+1) ⟨out.result,out.heap,ys⟩

theorem visit (hit : q.tick h s n = some step) (log : List Event) :
    VM.Trace (Callback.Profile.machine q.ops).expand
      (VM.start (headStep q s n) ⟨h,log⟩)
      (VM.start (.done (Observation.exit id step.result)) ⟨step.heap,step.event :: log⟩) :=
  VM.execution_iff.mpr ((Callback.Profile.tick q h log s n).forward _ hit)

theorem begin : Before q h s n [] h s n :=
  ⟨.empty,rfl,fun _ => VM.execution_iff.mpr .done⟩

theorem advance {p : Progress} (inside : n < q.length) (hit : q.tick h s n = some step)
    (move : nextStep step.result = .advance p)
    (later : Before q step.heap p (n+1) xs t u m) :
    Before q h s n (step.event :: xs) t u m := by
  refine ⟨.more inside hit move later.1,?_,?_⟩
  · rw [later.2.1,List.length_cons,Nat.succ_add,Nat.add_succ]
  · intro log
    have head := VM.execution_iff.mp (visit hit log)
    have ok : step.result = .normal (.more p) := by
      cases result : step.result with
      | normal v => cases v <;> rw [result] at move <;> cases move; rfl
      | _ => rw [result] at move; cases move
    rw [ok] at head
    rw [List.length_cons,prior,List.reverse_cons,List.append_assoc]
    exact VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨_,_,head,VM.execution_iff.mp (later.2.2 (step.event :: log))⟩)

theorem locate (seen : Visits q h s n out) (atEvent : out.events = xs ++ ev :: ys) :
    ∃ t u m step, Before q h s n xs t u m ∧ m < q.length ∧ q.tick t u m = some step ∧
      step.event = ev ∧ After q m step ys out := by
  induction seen generalizing xs with
  | done =>
    cases xs <;> cases atEvent
  | @stop _ _ _ current _ valid hit stop =>
    cases xs with
    | nil =>
      cases atEvent
      exact ⟨_,_,_,_,begin,valid,hit,rfl,.inl ⟨stop,rfl,rfl⟩⟩
    | cons x xs =>
      have bad : [] = xs ++ ev :: ys := (List.cons.inj atEvent).2
      cases xs <;> cases bad
  | @more _ _ _ current p tail valid hit move next ih =>
    cases xs with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj atEvent
      exact ⟨_,_,_,_,begin,valid,hit,rfl,.inr ⟨p,move,next⟩⟩
    | cons x xs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj atEvent
      obtain ⟨t,u,m,step,path,inside,ran,which,after⟩ := ih rest
      exact ⟨t,u,m,step,advance valid hit move path,inside,ran,which,after⟩

variable {ops : Ops S} {r : Objects.ArrayCallback.Request} {call : Objects.ArrayCallback.Invocation}

structure Site (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayCallback.Request)
    (out : Trail S) (xs : List Event) (ev : Event) (ys : List Event) where
  loop : Loop S
  seed : Objects.Heap S
  live : Objects.Heap S
  state : Progress
  turn : Tick S
  order : out.events = xs ++ ev :: ys
  prepared : Objects.ArrayCallback.prepare ops h r = some (.normal loop,seed)
  before : Before loop seed loop.begin 0 xs live state xs.length
  inside : xs.length < loop.length
  ran : loop.tick live state xs.length = some turn
  observed : turn.event = ev
  after : After loop xs.length turn ys out

theorem Whole.at_event (run : Whole ops h r out) (atEvent : out.events = xs ++ ev :: ys) :
    Nonempty (Site ops h r out xs ev ys) := by
  cases whole_iff.mp run with
  | typeError | thrown => cases xs <;> cases atEvent
  | ready valid steps =>
    obtain ⟨t,u,m,next,before,inside,hit,seen,after⟩ := locate steps atEvent
    have same := before.2.1
    rw [Nat.zero_add] at same
    cases same
    exact ⟨⟨_,_,t,u,next,atEvent,valid,before,inside,hit,seen,after⟩⟩

theorem Site.tick (atPos : Site ops h r out xs ev ys) (log : List Event) :
    VM.Trace (Callback.Profile.machine ops).expand
      (VM.start (headStep atPos.loop atPos.state xs.length) ⟨atPos.live,xs.reverse ++ log⟩)
      (VM.start (.done (Observation.exit id atPos.turn.result))
        ⟨atPos.turn.heap,ev :: (xs.reverse ++ log)⟩) := by
  have seen := visit atPos.ran (xs.reverse ++ log)
  rw [atPos.observed,prepared_ops atPos.prepared] at seen
  exact seen

theorem Site.invoked (atPos : Site ops h r out xs ev ys) (sends : ev.call = some call) :
    ∃ v start result finish,
      atPos.loop.probe atPos.live ev.index = some (.normal (some v),start) ∧
      atPos.loop.callFor atPos.state ev.index v = some call ∧
      ops.invoke start call = some (result,finish) ∧
      (∀ log, VM.Trace (Callback.Profile.machine ops).expand
        (VM.start (.send call) ⟨start,ev :: (xs.reverse ++ log)⟩)
        (VM.start (.done (Observation.exit id result)) ⟨finish,ev :: (xs.reverse ++ log)⟩)) ∧
      Objects.Outcome.bind (result,finish)
        (fun w k => atPos.loop.result k atPos.state ev.index v w) =
        some (atPos.turn.result,atPos.turn.heap) := by
  obtain ⟨v,start,⟨result,finish⟩,read,args,body,after⟩ := actual_invocation atPos.ran
    (atPos.observed.symm ▸ sends)
  rw [atPos.observed] at read args after
  rw [prepared_ops atPos.prepared] at body
  exact ⟨v,start,result,finish,read,args,body,fun _ => VM.execution_iff.mpr
    ((Callback.Profile.Flat.invoke call _).forward _ body),after⟩

theorem Site.last (atPos : Site ops h r out xs ev ys) {v : Objects.Completion Objects.Value}
    (stop : nextStep atPos.turn.result = .finish v) :
    out.result = v ∧ out.heap = atPos.turn.heap ∧ ys = [] := by
  rcases atPos.after with ⟨hit,done,heap⟩ | ⟨_,next,_⟩
  · rw [stop] at hit; cases hit; exact ⟨rfl,heap.symm,done⟩
  · rw [stop] at next; cases next

end JsProof.JSCert.Registered.CallbackSegment
