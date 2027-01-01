import FlowModuleThenDrive

/-!
Every completed reaction contributes exactly its own operation to the
event log, after any namespace reads or mutation in the handler. Thus
the job count can be recovered from the observed event trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open Objects.Assign (bind_some_iff)

theorem deliver_frame {r : Request} {s t : State} {v out : Outcome}
    {op : ModuleThen.Op} (run : ModuleThen.deliver r s v op = some (out,t)) :
    t.events = s.events ∧ t.engine = s.engine := by
  cases op <;> rw [ModuleThen.deliver] at run
  case consume =>
    obtain ⟨_,_,next⟩ := bind_some_iff.mp run
    obtain ⟨⟨_,_⟩,_,done⟩ := bind_some_iff.mp next
    cases done
    exact ⟨rfl,rfl⟩
  case checkCount =>
    split at run
    · cases run; exact ⟨rfl,rfl⟩
    · obtain ⟨_,_,done⟩ := bind_some_iff.mp run
      cases done
      exact ⟨rfl,rfl⟩
  all_goals
    obtain ⟨_,_,done⟩ := bind_some_iff.mp run
    cases done
    exact ⟨rfl,rfl⟩

def operation (j : Job) : ModuleThen.Op := j.1.op

variable {r : Request} {s t : State} {jobs : List Job}

theorem logged {j : Job} (h : react r s j = some t) :
    t.events = s.events ++ [operation j] := by
  rw [react] at h
  obtain ⟨⟨out,u⟩,body,more⟩ := bind_some_iff.mp h
  obtain ⟨eng,_,done⟩ := bind_some_iff.mp more
  cases done
  exact congrArg (fun log => log ++ [operation j]) (deliver_frame body).1

theorem events (run : Reactions.Runs (engine r) s jobs t) :
    t.events = s.events ++ jobs.map operation := by
  induction run with
  | idle => exact (List.append_nil _).symm
  | @next start mid last j js tail head one _ ih =>
    change react r (pop start start.engine.queue.tail) j = some mid at one
    rw [ih,logged one,List.append_assoc]
    rfl

theorem initial_events {w : World} (h : ModuleThen.initial r w = some s) : s.events = [] := by
  rw [ModuleThen.initial] at h
  obtain ⟨_,_,next⟩ := bind_some_iff.mp h
  split at next <;>
    obtain ⟨_,_,more⟩ := bind_some_iff.mp next <;>
    obtain ⟨_,_,done⟩ := bind_some_iff.mp more <;> cases done <;> rfl

theorem order {w : World} (init : ModuleThen.initial r w = some s)
    (run : Reactions.Runs (engine r) s jobs t) (post : ModuleThen.Delivered r t) :
    jobs.map operation = r.operations := by
  have h := events run
  rw [initial_events init,List.nil_append] at h
  exact h.symm.trans post.trace

end JsProof.Test262.ModuleThenComposition
