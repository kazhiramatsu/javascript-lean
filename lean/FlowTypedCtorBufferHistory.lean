import FlowTypedCtorBufferStep

/-!
A window can contain several successful and several failing calls.
The event history carries every completion, including fault stages.
The detach counter is inspected only after the last assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


def batch (e : Element) (b : Backing) := Flow.Events.compile (step e b)

inductive History (e : Element) (b : Backing) : List Check → State → List Answer → State → Prop where
  | nil {s : State} : History e b [] s [] s
  | more {x : Check} {xs : List Check} {s t u : State} {out : Answer} {rest : List Answer} :
      Observed e b x s out t → History e b xs t rest u →
      History e b (x :: xs) s (out :: rest) u

variable {log : List Answer}

theorem batch_iff : Trace (batch e b xs) s log t ↔ History e b xs s log t := by
  rw [Trace,Flow.VM.execution_iff,batch]
  induction xs generalizing s log with
  | nil =>
    constructor
    · intro run; cases run; exact .nil
    · intro h; cases h; exact .done
  | cons x xs ih =>
    rw [Flow.Events.cons]
    constructor
    · rintro ⟨_,_,_,head,tail,rfl⟩
      exact .more (step_iff.mp (Flow.VM.execution_iff.mpr head)) (ih.mp tail)
    · intro h
      cases h with
      | more a r =>
        exact ⟨_,_,_,Flow.VM.execution_iff.mp (step_iff.mpr a),ih.mpr r,rfl⟩

theorem append :
    Trace (batch e b (xs ++ ys)) s log t ↔
      ∃ l mid r, Trace (batch e b xs) s l mid ∧ Trace (batch e b ys) mid r t ∧ log = l ++ r :=
  Flow.Events.trace_append

theorem event_count (events : Trace (batch e b xs) s log t) : log.length = xs.length :=
  Flow.Events.length (Flow.VM.execution_iff.mp events)

def window (host : Bool) (e : Element) (b : Backing) (xs : List Check) : Code State (List Answer) :=
  (batch e b xs).bind fun log =>
    .read fun s => Flow.Linear.require (s.detached = if host then 1 else 0) (.done log)

theorem window_iff : Trace (window host e b xs) s log t ↔
    History e b xs s log t ∧ t.detached = (if host then 1 else 0) := by
  rw [window,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    rw [Flow.Runs.read_iff,require_iff] at last
    obtain ⟨finish,done⟩ := last
    cases done
    exact ⟨batch_iff.mp (Flow.VM.execution_iff.mpr first),finish⟩
  · rintro ⟨events,finish⟩
    exact ⟨log,t,Flow.VM.execution_iff.mp (batch_iff.mpr events),
      .read (require_iff.mpr ⟨finish,.done⟩)⟩

theorem sequence_iff :
    (∃ log t, Trace (window host e b xs) s log t) ↔ Sequence host e b xs s := by
  constructor
  · rintro ⟨_,_,run⟩
    obtain ⟨events,finish⟩ := window_iff.mp run
    clear run
    induction events with
    | nil => exact .done finish
    | more ok _ ih => exact .more ok.path ok.args ok.made ok.assertion (ih finish)
  · intro good
    induction good with
    | done finish => exact ⟨_,_,window_iff.mpr ⟨.nil,finish⟩⟩
    | more path args made claim rest ih =>
      obtain ⟨_,_,run⟩ := ih
      obtain ⟨events,finish⟩ := window_iff.mp run
      exact ⟨_,_,window_iff.mpr ⟨.more ⟨path,args,made,claim⟩ events,finish⟩⟩

end JsProof.Test262.TypedCtorBufferComposition
