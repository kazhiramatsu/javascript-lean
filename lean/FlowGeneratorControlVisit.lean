import FlowGeneratorControlPlan

/-! A host effect can be reached before the body finishes. On a finished
segment the recorded input and result pairs are exactly the visits with
the host's response at the visited state. No effects run beyond yield. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)

variable {S W χ : Type}

inductive Reaches (host : Host χ S) : Body χ → S → χ → S → Prop where
  | here {op k s} : Reaches host (.perform op k) s op s
  | later {s op v t k query atStore} :
      host s op = some (v,t) → Reaches host (k v) t query atStore →
      Reaches host (.perform op k) s query atStore

variable {host : Host χ S} {ops : χ → Code S V} {l : Projection S W} {body : Body χ}
  {s h : S} {w u : W} {query : χ} {v : V} {r : Receipt χ S}

theorem Fits.visits (fit : Fits host ops) :
    Visits (Flow.Linear.Port.expand l ops) (lower l body) w query u ↔
      Reaches host body (l.view w) query (l.view u) ∧ u = l.put w (l.view u) := by
  induction body generalizing w with
  | stop | pause =>
    rw [lower]
    constructor
    · intro h; cases h with | read step => cases step
    · rintro ⟨h,_⟩; cases h
  | perform op k ih =>
    rw [lower]
    constructor
    · intro visit
      cases visit with
      | here => exact ⟨.here,(l.put_read _).symm⟩
      | inside hidden => exact False.elim (Flow.Linear.Port.visits hidden)
      | after first rest =>
        obtain ⟨y,ran,rfl⟩ := Flow.Linear.Port.runs.mp first
        rw [fit] at ran
        rcases Visits.bind_iff.mp rest with later|⟨_,_,_,bad⟩
        · obtain ⟨more,eq⟩ := (ih _).mp later
          rw [l.read_put] at more
          rw [l.last] at eq
          exact ⟨.later ran more,eq⟩
        · cases bad
    · rintro ⟨h,eq⟩
      generalize observed : l.view u = endState at h
      cases h with
      | here => rw [observed,l.put_read] at eq; rw [eq]; exact .here
      | @later _ _ value t _ _ _ ran more =>
        apply Visits.after (a := value) (t := l.put w t)
        · exact Flow.Linear.Port.runs.mpr ⟨t,(fit op _).trans ran,rfl⟩
        · apply Visits.bind_iff.mpr
          left
          apply (ih value).mpr
          rw [l.read_put,l.last,observed]
          rw [observed] at eq
          exact ⟨more,eq⟩

theorem recorded (tr : GeneratorControl.Trace host body s r) :
    (query,v) ∈ r.events ↔ ∃ h t, Reaches host body s query h ∧ host h query = some (v,t) := by
  induction tr with
  | stop | pause =>
    constructor
    · intro h; cases h
    · rintro ⟨_,_,h,_⟩; cases h
  | @step s op x t out k head _ ih =>
    rw [GeneratorControl.Receipt.before]
    constructor
    · intro member
      cases member with
      | head => exact ⟨s,t,.here,head⟩
      | tail _ rest =>
        obtain ⟨h,endState,prior,ran⟩ := ih.mp rest
        exact ⟨h,endState,.later head prior,ran⟩
    · rintro ⟨h,endState,reach,ran⟩
      cases reach with
      | here => cases Option.some.inj (ran.symm.trans head); exact .head _
      | later first later =>
        cases Option.some.inj (first.symm.trans head)
        exact .tail _ (ih.mpr ⟨_,_,later,ran⟩)

theorem Fits.events (fit : Fits host ops) (run : Segment l ops body w r) :
    (query,v) ∈ r.events ↔
      ∃ u t, Visits (Flow.Linear.Port.expand l ops) (lower l body) w query u ∧
        host (l.view u) query = some (v,t) := by
  rw [recorded (fit.segment.mp run)]
  constructor
  · rintro ⟨h,t,reach,ran⟩
    refine ⟨l.put w h,t,fit.visits.mpr ?_,?_⟩
    · rw [l.read_put]; exact ⟨reach,rfl⟩
    · rw [l.read_put]; exact ran
  · rintro ⟨u,t,atOp,ran⟩
    exact ⟨_,t,(fit.visits.mp atOp).1,ran⟩

end JsProof.Test262.GeneratorControlComposition
