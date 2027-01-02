import JModelAsyncCheckpoint
import JModelAsyncCompose

/-!
Execute the complete Script on the same VM as the job processor.
The host reads the recorded result only at quiescence. The job bound
needed by the concrete checker is exactly the length of this history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear

def Trace {W : Type} (w : W) (code : List Async.Statement) (s : Store) (m : Async.Main)
    (first : Store) (js : List Job) (verdict : Async.Verdict) (last : Store) :=
  Checkpoint.Trace (AsyncDriver.processor processor) (Cell.right.embed (statements code))
    (fun m pair => Async.verdict m pair.2)
    (w,s) m (w,first) js verdict (w,last)

variable {W : Type} {w : W} {code : List Async.Statement}
  {s first last : Store} {m : Async.Main} {js : List Job} {v : Async.Verdict}

theorem trace_iff : Trace w code s m first js v last ↔
    Async.scriptRun s code = some (m,first) ∧
    Reactions.Runs scheduler first js last ∧ Async.verdict m last = v := by
  rw [Trace,Checkpoint.framed,and_iff_right rfl,and_iff_right rfl,
    Checkpoint.trace_iff,statements_eq]
  exact Iff.rfl

theorem split {xs ys : List Async.Statement} :
    Trace w (xs ++ ys) s m first js v last ↔
    ∃ prior u, AsyncMachine.Ends (statements xs) s prior u ∧
      AsyncMachine.Ends (next ys prior) u m first ∧
      Reactions.Runs scheduler first js last ∧ Async.verdict m last = v := by
  rw [trace_iff,← statements_eq,← Flow.Linear.trace_iff]
  constructor
  · rintro ⟨start,run,answer⟩
    obtain ⟨a,u,x,y⟩ := compose.mp start
    exact ⟨a,u,x,y,run,answer⟩
  · rintro ⟨a,u,x,y,run,answer⟩
    exact ⟨compose.mpr ⟨a,u,x,y⟩,run,answer⟩

theorem budget {p : Async.Program}
    (trace : Trace w p.statements {} m first js v last) (n : Nat) :
    p.run n = some (m,last) ↔ js.length ≤ n := by
  obtain ⟨start,jobs,_⟩ := trace_iff.mp trace
  rw [Async.Program.run,start]
  dsimp only [Bind.bind,Option.bind]
  rw [drain_eq]
  constructor
  · intro done
    cases h : scheduler.run first n with
    | none => rw [h] at done; cases done
    | some u => exact (jobs.budget n).mp ⟨u,h⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [jobs.replay extra]
    rfl

theorem unique {m' : Async.Main} {u t : Store} {more : List Job} {z : Async.Verdict}
    (one : Trace w code s m first js v last) (two : Trace w code s m' u more z t) :
    m = m' ∧ first = u ∧ js = more ∧ v = z ∧ last = t := by
  obtain ⟨main,entry,jobs,obs,exit⟩ := Checkpoint.unique one two
  exact ⟨main,(Prod.mk.inj entry).2,jobs,obs,(Prod.mk.inj exit).2⟩

end JsProof.JSCert.Registered.AsyncScript
