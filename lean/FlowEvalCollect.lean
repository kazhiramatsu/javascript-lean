import FlowClassEvents
import FlowAnnexEvalCells

/-!
Flatten per-command logs after running each command against the
previous poststate. A command can produce no observation and still
modify the store. Both splitting and joining keep such commands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalCollect
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
variable {S C E : Type} {step : C → Code S (List E)} {s t u : S} {obs : List E}
  {xs ys : List C} {x : C}


def run (step : C → Code S (List E)) (xs : List C) :=
  (Flow.Events.compile step xs).bind fun parts => .done parts.flatten

theorem run_iff : Trace (run step xs) s obs t ↔
    ∃ parts, Trace (Flow.Events.compile step xs) s parts t ∧ obs = parts.flatten := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨_,_,ran,done⟩
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    exact ⟨_,ran,rfl⟩
  · rintro ⟨_,ran,rfl⟩
    exact ⟨_,_,ran,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem nil : Trace (run step []) s obs t ↔ obs = [] ∧ s = t := by
  rw [run,Flow.Events.compile,Trace,trace_iff]
  exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨a,b⟩ => by cases a;cases b;rfl⟩

theorem cons : Trace (run step (x :: xs)) s obs t ↔
    ∃ first mid rest, Trace (step x) s first mid ∧ Trace (run step xs) mid rest t ∧ obs = first ++ rest := by
  rw [run_iff]
  constructor
  · rintro ⟨parts,ran,rfl⟩
    obtain ⟨_,_,_,one,tail,rfl⟩ := Flow.Events.cons.mp (Flow.VM.execution_iff.mp ran)
    exact ⟨_,_,_,Flow.VM.execution_iff.mpr one,
      run_iff.mpr ⟨_,Flow.VM.execution_iff.mpr tail,rfl⟩,rfl⟩
  · rintro ⟨_,_,_,first,tail,rfl⟩
    obtain ⟨_,steps,rfl⟩ := run_iff.mp tail
    exact ⟨_,Flow.VM.execution_iff.mpr (Flow.Events.cons.mpr
      ⟨_,_,_,Flow.VM.execution_iff.mp first,Flow.VM.execution_iff.mp steps,rfl⟩),rfl⟩

theorem append : Trace (run step (xs ++ ys)) s obs t ↔
    ∃ left mid right, Trace (run step xs) s left mid ∧ Trace (run step ys) mid right t ∧
      obs = left ++ right := by
  rw [run_iff]
  constructor
  · rintro ⟨_,ran,rfl⟩
    obtain ⟨_,_,_,first,last,rfl⟩ := Flow.Events.trace_append.mp ran
    exact ⟨_,_,_,run_iff.mpr ⟨_,first,rfl⟩,run_iff.mpr ⟨_,last,rfl⟩,List.flatten_append⟩
  · rintro ⟨_,_,_,left,right,rfl⟩
    obtain ⟨_,first,rfl⟩ := run_iff.mp left
    obtain ⟨_,last,rfl⟩ := run_iff.mp right
    exact ⟨_,Flow.Events.trace_append.mpr ⟨_,_,_,first,last,rfl⟩,List.flatten_append.symm⟩

end JsProof.Test262.EvalCollect
