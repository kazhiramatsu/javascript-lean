import FlowBoundCommands
import FlowRun

/-! Replay saved bindings, mutations, descriptor changes and observations
from the fresh wrapper. At every split the complete heap and captured
arguments are passed to the continuation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundCommands
open BoundSurface

def Executes (h : BoundSurface.Store) (es : List Event) (t : BoundSurface.Store) :=
  Flow.VM.Trace expand (Flow.VM.start (Flow.Series.compile event es) h)
    (Flow.VM.start (.done ()) t)

variable {h t u : BoundSurface.Store} {es xs ys : List Event} {p : BoundSurface.Program}

theorem runs_iff :
    Flow.Runs system (Flow.Series.compile event es) h () t ↔ BoundSurface.Sequence h es t := by
  induction es generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .done),fun ran => by cases ran; rfl⟩
  | cons e es ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,step,rest⟩; exact .next (event_iff.mp step) (ih.mp rest)
    · intro seq
      cases seq with
      | next step rest => exact ⟨_,event_iff.mpr step,ih.mpr rest⟩

theorem execution_iff : Executes h es t ↔ BoundSurface.Sequence h es t :=
  Flow.VM.execution_iff.trans runs_iff

theorem append_iff : Executes h (xs ++ ys) t ↔
    ∃ mid, Executes h xs mid ∧ Executes mid ys t :=
  Flow.Series.trace_append

theorem unique (a : Executes h es t) (b : Executes h es u) : t = u :=
  ((Flow.VM.execution_iff.mp a).deterministic (Flow.VM.execution_iff.mp b)).2

def Accepted (p : BoundSurface.Program) :=
  p.events.any observes = true ∧ ∃ h t, BoundSurface.create p.decl = some h ∧
    h.node wrapper = some (fieldsFree p.decl) ∧ h.extra.captured = some (bound p.decl) ∧
    callable h wrapper = true ∧ Executes h p.events t

theorem accepted_iff : Accepted p ↔ BoundSurface.Verified p :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => execution_iff

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Accepted p

theorem pass_iff {strict src} : Pass strict src ↔ BoundSurface.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => accepted_iff

end JsProof.Test262.BoundCommands
