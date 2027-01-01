import FlowAsyncPatternThrowObserve
import FlowBindingFile

/-! Retain the failure state as the result. Assert the expected
    exception, leave the parameter environment and execute subsequent
    checks. The endpoint agrees with the ordinary binding machine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPatternThrowComposition
open AsyncPatternThrow
open BindingComposition (Reply Task machine expansion Code atomic atomStep chain next value Exact
  sequence_exact setup_exact binding_exact test_exact)
open Destructuring (entryState test global)
open Flow (Runs)

variable {p : AsyncPatternThrow.Program} {s t u : Store} {v : Val}

def returnToCaller : Code Unit :=
  next (atomStep (Destructuring.checked true)) fun _ => atomStep Destructuring.leaveScope

theorem returning_iff {out : Reply} :
    Runs machine returnToCaller s out t ↔ out = .ok () ∧ t = outer s := by
  have exactCode : Exact machine returnToCaller
      (Destructuring.checked true >>= fun _ => Destructuring.leaveScope) :=
    chain (atomic _) fun _ => atomic _
  rw [exactCode]
  change some (Except.ok (),outer s) = some (out,t) ↔ _
  rw [Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

def after (p : AsyncPatternThrow.Program) : Plan Unit :=
  returnToCaller.bind fun
  | .ok () => (again p.again).bind fun _ => counters p.checks
  | .error _ => .blocked "cannot resume outside parameter scope"

theorem after_iff : Runs machine (after p) s () t ↔
    Observations p s ∧ t = finalState p s := by
  rw [after,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨rfl,rfl⟩ := returning_iff.mp first
    obtain ⟨⟨⟩,_,probe,checks⟩ := Runs.bind_iff.mp tail
    obtain ⟨closed,rfl⟩ := (again_iff rfl).mp probe
    obtain ⟨values,last⟩ := (counters_iff rfl).mp checks
    exact ⟨⟨closed,values⟩,last⟩
  · rintro ⟨obs,rfl⟩
    exact ⟨_,_,returning_iff.mpr ⟨rfl,rfl⟩,
      Runs.bind_iff.mpr ⟨(),_,(again_iff rfl).mpr ⟨obs.closed,rfl⟩,
        (counters_iff rfl).mpr ⟨obs.values,rfl⟩⟩⟩

def compile (p : AsyncPatternThrow.Program) : Plan Store :=
  (interrupt p).bind fun _ => .read fun halted =>
    (after p).bind fun _ => .done halted

def Evaluates (p : AsyncPatternThrow.Program) (halted last : Store) :=
  Flow.VM.Trace expansion (Flow.VM.start (compile p) (entryState p.call))
    (Flow.VM.start (.done halted) last)

theorem execution_iff :
    Evaluates p s t ↔ AsyncPatternThrow.Execution p s ∧ t = finalState p s := by
  rw [Evaluates,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,stop,rest⟩
    rw [Runs.read_iff,Runs.bind_iff] at rest
    obtain ⟨⟨⟩,_,run,done⟩ := rest
    cases done
    obtain ⟨checked,eq⟩ := after_iff.mp run
    exact ⟨⟨interrupted.mp stop,checked⟩,eq⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨(),_,interrupted.mpr ok.halted,.read
      (Runs.bind_iff.mpr ⟨(),_,after_iff.mpr ⟨ok.observations,rfl⟩,.done⟩)⟩

def Shared (p : AsyncPatternThrow.Program) (t : Store) : Prop :=
  BindingComposition.Evaluates (BindingComposition.program false p.call)
    (entryState p.call) (.ok ()) t

theorem shared_iff (run : Evaluates p s t) : Shared p u ↔ u = t := by
  obtain ⟨proof,rfl⟩ := execution_iff.mp run
  constructor
  · exact fun ok => proof.shared_unique (BindingComposition.execution_iff.mp ok)
  · rintro rfl
    exact BindingComposition.execution_iff.mpr proof.shared

theorem unique {v : Store} (left : Evaluates p s t) (right : Evaluates p u v) :
    s = u ∧ t = v := by
  obtain ⟨a,rfl⟩ := execution_iff.mp left
  obtain ⟨b,rfl⟩ := execution_iff.mp right
  cases a.unique b
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncPatternThrowComposition
