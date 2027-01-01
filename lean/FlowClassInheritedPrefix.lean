import FlowProfileAgreement
import FlowEffect

/-! Split an iteration at its exact terminal event. Earlier ticks are
    individually executable on the same VM, including their writes.
    Preparation failure and exhaustion of the captured range are
    separate. Neither needs a synthetic callback event. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile.Terminal
open Objects.ArrayCallback

variable {S : Type}

def Observed (q : Objects.ArrayCallback.Loop S) (h : Store S) (s : Progress) (i : Nat)
    (step : Tick S) : Prop :=
  q.tick h s i = some step ∧
  ∀ log, VM.Trace (machine q.ops).expand
    (VM.start (Algorithm.tick (hooks q.ops) (view q) s ((view q).index i)) ⟨h,log⟩)
    (VM.start (.done (advance log step).1) (advance log step).2)

inductive Earlier (q : Objects.ArrayCallback.Loop S) :
    Store S → Progress → Nat → List Event → Store S → Progress → Nat → Prop where
  | nil : Earlier q h s i [] h s i
  | cons : i < q.length → Observed q h s i step →
      nextStep step.result = .advance next →
      Earlier q step.heap next (i+1) events t u j →
      Earlier q h s i (step.event :: events) t u j

variable {q : Objects.ArrayCallback.Loop S} {h t : Store S}
  {s u : Progress} {i j : Nat} {step : Tick S} {out : Trail S} {events : List Event}

theorem observed (hit : q.tick h s i = some step) : Observed q h s i step :=
  ⟨hit,fun log => VM.execution_iff.mpr ((tick q h log s i).forward step hit)⟩

theorem previous (steps : Earlier q h s i events t u j) :
    Prefix q h s i t u j ∧ j = i + events.length := by
  induction steps with
  | nil => exact ⟨.empty,rfl⟩
  | cons valid one next _ ih =>
    exact ⟨.more valid one.1 next ih.1,by rw [ih.2,List.length_cons,Nat.succ_add]; rfl⟩

def Last (q : Objects.ArrayCallback.Loop S) (h : Store S) (s : Progress) (i : Nat)
    (events : List Event) (out : Trail S) : Prop :=
  (¬ i < q.length) ∧ out = ⟨q.finish s,h,events⟩ ∨
  i < q.length ∧ ∃ step, Observed q h s i step ∧
    nextStep step.result = .finish out.result ∧ out.heap = step.heap ∧
    out.events = events ++ [step.event]

theorem cut (visits : Visits q h s i out) :
    ∃ t u j events, Earlier q h s i events t u j ∧ Last q t u j events out := by
  induction visits with
  | done past => exact ⟨_,_,_,_,.nil,.inl ⟨past,rfl⟩⟩
  | stop valid hit endAt =>
    exact ⟨_,_,_,_,.nil,.inr ⟨valid,_,observed hit,endAt,rfl,rfl⟩⟩
  | more valid hit moved _ ih =>
    obtain ⟨t,u,j,evs,path,rest⟩ := ih
    refine ⟨_,_,_,_,.cons valid (observed hit) moved path,?_⟩
    rcases rest with ⟨past,rfl⟩|⟨within,final,last,eq,endAt,eqs⟩
    · exact .inl ⟨past,rfl⟩
    · exact .inr ⟨within,final,last,eq,endAt,congrArg (List.cons _) eqs⟩

def Segment (ops : Ops S) (h : Store S) (r : Input) (out : Trail S) : Prop :=
  (Objects.ArrayCallback.prepare ops h r = some (.typeError,out.heap) ∧ out.result = .typeError ∧ out.events = []) ∨
  (∃ e, Objects.ArrayCallback.prepare ops h r = some (.throwValue e,out.heap) ∧
    out.result = .throwValue e ∧ out.events = []) ∨
  ∃ q start t u j events, Objects.ArrayCallback.prepare ops h r = some (.normal q,start) ∧
    Earlier q start q.begin 0 events t u j ∧ Last q t u j events out

theorem segment {ops : Ops S} {r : Input} (run : Executes ops h r out) :
    Segment ops h r out := by
  cases run with
  | typeError fail => exact .inl ⟨fail,rfl,rfl⟩
  | thrown fail => exact .inr (.inl ⟨_,fail,rfl,rfl⟩)
  | ready setup visit =>
    obtain ⟨_,_,_,_,steps,final⟩ := cut visit
    exact .inr (.inr ⟨_,_,_,_,_,_,setup,steps,final⟩)

end JsProof.Flow.Callback.Profile.Terminal
