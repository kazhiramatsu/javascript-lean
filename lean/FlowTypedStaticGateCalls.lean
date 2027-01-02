import FlowTypedStaticGateStep

/-! Each call has its own bound. The receiver heap and its effect log
are threaded through the entire list, including the final assertion
about the number of constructor invocations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGateComposition
open TypedStaticGate
open Objects.TypedArrays.Static (Phase End)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedStaticGate.Program} {c : Call} {n : Nat}
open Flow.Linear (require_iff)
variable {cs : List Call}

def steps (p : TypedStaticGate.Program) : List Call → List Nat → Code Memory Unit
  | [],[] => .read fun h => require
      (p.expectedCount.getD h.extra.count = h.extra.count) (.done ())
  | x::xs,k::ks =>
    (isolate () (method p.input x.method)).bind fun _ =>
      (step p x k).bind fun _ => steps p xs ks
  | [],_::_ | _::_,[] => .blocked "need one bound per call"

def All (p : TypedStaticGate.Program) (h : Memory) (cs : List Call) :=
  ∃ ks t, Trace (steps p cs ks) h () t

theorem steps_iff : All p h cs ↔ Executed p h cs := by
  induction cs generalizing h with
  | nil =>
    constructor
    · rintro ⟨_ | ⟨k,ks⟩,t,ran⟩ <;> rw [steps,Trace,Flow.VM.execution_iff] at ran
      · cases ran with
        | read ran =>
          obtain ⟨last,_⟩ := require_iff.mp ran
          change p.expectedCount.getD h.extra.count = h.extra.count at last
          refine .done (fun n eq => ?_)
          rw [eq] at last
          exact last.symm
      · cases ran
    · intro ran
      cases ran with
      | done eq =>
        refine ⟨[],h,Flow.VM.execution_iff.mpr (.read (require_iff.mpr ⟨?_,.done⟩))⟩
        change p.expectedCount.getD h.extra.count = h.extra.count
        cases expected : p.expectedCount with
        | none => rfl
        | some n => exact (eq n expected).symm
  | cons c cs ih =>
    constructor
    · rintro ⟨_ | ⟨k,ks⟩,t,ran⟩ <;> rw [steps,Trace,Flow.VM.execution_iff] at ran
      · cases ran
      · obtain ⟨⟨⟨⟩,⟨⟩⟩,m,a,b⟩ := Runs.bind_iff.mp ran
        obtain ⟨_,rfl⟩ := isolate_iff.mp a
        obtain ⟨⟨⟩,u,x,y⟩ := Runs.bind_iff.mp b
        obtain ⟨out,one,rfl⟩ := step_iff.mp ⟨k,Flow.VM.execution_iff.mpr x⟩
        exact .next one (ih.mp ⟨ks,t,Flow.VM.execution_iff.mpr y⟩)
    · intro ran
      cases ran with
      | next first rest =>
        obtain ⟨k,x⟩ := step_iff.mpr ⟨_,first,rfl⟩
        obtain ⟨ks,t,y⟩ := ih.mpr rest
        refine ⟨k::ks,t,?_⟩
        rw [steps,Trace,Flow.VM.execution_iff,Runs.bind_iff]
        exact ⟨((),()),h,isolate_iff.mpr
          ⟨Flow.VM.execution_iff.mp (method_iff.mpr first.resolved),rfl⟩,
          Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp x,Flow.VM.execution_iff.mp y⟩⟩

def trial (p : TypedStaticGate.Program) (ks : List Nat) : Code Unit Unit :=
  (isolate (initial p.input) (steps p p.calls ks)).bind fun _ => .done ()

theorem trial_iff : (∃ ks, Trace (trial p ks) () () ()) ↔ Run p := by
  rw [Run,← steps_iff]
  constructor
  · rintro ⟨ks,ran⟩
    rw [trial,Trace,Flow.VM.execution_iff,Runs.bind_iff] at ran
    obtain ⟨⟨⟨⟩,t⟩,_,done,_⟩ := ran
    exact ⟨ks,t,Flow.VM.execution_iff.mpr (isolate_iff.mp done).1⟩
  · rintro ⟨ks,t,ran⟩
    refine ⟨ks,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ?_)⟩
    exact ⟨((),t),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩

end JsProof.Test262.TypedStaticGateComposition
