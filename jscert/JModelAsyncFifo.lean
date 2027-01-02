import FlowQueue

/-!
Run a FIFO engine beside any caller. Every pop happens before its
handler, and a handler can enqueue more reactions. The entire order
of jobs and the full reaction state are preserved in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncFifo
open Test262 Test262.Reactions

variable {S J W : Type} {e : Engine S J} {jobs : List J}

def beside (e : Engine S J) : Engine (W × S) J where
  queue p := e.queue p.2
  pop p := (p.1,e.pop p.2)
  handle p job := (e.handle p.2 job).map fun t => (p.1,t)

theorem project {s t : W × S} (run : Reactions.Runs (beside e) s jobs t) :
    s.1 = t.1 ∧ Reactions.Runs e s.2 jobs t.2 := by
  induction run with
  | idle empty => exact ⟨rfl,.idle empty⟩
  | @next s mid t head rest tail queue step _ ih =>
    change (e.handle (e.pop s.2) head).map (fun u => (s.1,u)) = some mid at step
    cases h : e.handle (e.pop s.2) head with
    | none => rw [h] at step; cases step
    | some u =>
      rw [h,Option.map_some] at step
      cases step
      exact ⟨ih.1,.next queue h ih.2⟩

theorem lifted {s t : S} (w : W) (run : Reactions.Runs e s jobs t) :
    Reactions.Runs (beside e) (w,s) jobs (w,t) := by
  induction run with
  | idle empty => exact .idle empty
  | next queue step _ ih =>
    refine .next queue ?_ ih
    exact congrArg (Option.map fun u => (w,u)) step

theorem frame {s t : S} {w u : W} :
    QueueComposition.Executes (beside e) (w,s) jobs (u,t) ↔
      w = u ∧ QueueComposition.Executes e s jobs t := by
  rw [QueueComposition.executes_iff,QueueComposition.executes_iff]
  constructor
  · exact project
  · rintro ⟨rfl,run⟩; exact lifted _ run

end JsProof.JSCert.Registered.AsyncFifo
