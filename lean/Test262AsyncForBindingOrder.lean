import Test262AsyncForBindingDelta

/-!
Split an actual FIFO run into the prefix, the unique binding job, the
intervening jobs (including any close), the unique observer, and the tail.
A quiet segment can alter promise and iterator state but preserves the full
binding state, including writes and exceptions.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Reactions
open Destructuring (State)

structure Step (p : Program) (helpers : Bool) (s : World) (job : Job) (t : World) : Prop where
  head : ∃ js, s.core.tasks.queue = job :: js
  run : handle p helpers (pop s) job = some t

inductive Quiet (p : Program) (helpers : Bool) : World → List Job → World → Prop where
  | nil : Quiet p helpers s [] s
  | cons : Step p helpers s job t → t.stage = s.stage →
      Quiet p helpers t jobs u → Quiet p helpers s (job :: jobs) u

variable {p : Program} {helpers : Bool} {s t u : World} {job : Job} {jobs : List Job}

theorem Step.effects (step : Step p helpers s job t) : Delta p helpers (pop s) t :=
  handled step.run

theorem Step.input (step : Step p helpers s job t) : t.start = s.start :=
  step.effects.input

theorem Quiet.frame (h : Quiet p helpers s jobs t) :
    t.start = s.start ∧ t.stage = s.stage := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons step eq _ ih => exact ⟨ih.1.trans step.input,ih.2.trans eq⟩

theorem Quiet.attach {rest : List Job} (quiet : Quiet p helpers s jobs t)
    (tail : Runs (engine p helpers) t rest u) :
    Runs (engine p helpers) s (jobs ++ rest) u := by
  induction quiet with
  | nil => exact tail
  | cons edge _ _ ih =>
    obtain ⟨_,q⟩ := edge.head
    exact .next q edge.run (ih tail)

theorem first_change (run : Runs (engine p helpers) s jobs t) (diff : t.stage ≠ s.stage) :
    ∃ left j rest a b, jobs = left ++ j :: rest ∧ Quiet p helpers s left a ∧
      Step p helpers a j b ∧ b.stage ≠ a.stage ∧ Runs (engine p helpers) b rest t := by
  induction run with
  | idle _ => exact False.elim (diff rfl)
  | @next s u t j js history head call rest ih =>
    have step : Step p helpers s j u := ⟨⟨js,head⟩,call⟩
    cases step.effects with
    | same _ eq =>
      obtain ⟨l,k,r,a,b,tr,pre,e,changed,endRun⟩ := ih (fun same => diff (same.trans eq))
      exact ⟨j :: l,k,r,a,b,congrArg (List.cons j) tr,.cons step eq pre,e,changed,endRun⟩
    | bound fromStage _ toStage | observed fromStage _ toStage =>
      refine ⟨[],j,history,s,u,rfl,.nil,step,?_,rest⟩
      intro same
      cases (toStage.symm.trans (same.trans fromStage))

theorem quiet_tail {r d final} (run : Runs (engine p helpers) s jobs t)
    (done : s.stage = .observed r d final) : Quiet p helpers s jobs t := by
  induction run with
  | idle _ => exact .nil
  | @next s u t j js history head call rest ih =>
    have step : Step p helpers s j u := ⟨⟨js,head⟩,call⟩
    have eq := step.effects.observed_frame (r := r) (d := d) (final := final) done
    exact .cons step (eq.trans done.symm) (ih eq)

structure BindStep (p : Program) (helpers : Bool) (s : World) (j : Job) (t : World)
    (r : Exit) (d : State) : Prop where
  step : Step p helpers s j t
  before : s.stage = .waiting
  committed : t.stage = .bound r d
  result : (binding p helpers s.start.ref).run s.start.data = some (r,d)
  scheduled : advance p ((pop s).core.push .resume) d r = some t.core

structure InspectStep (p : Program) (helpers : Bool) (s : World) (j : Job) (t : World)
    (r : Exit) (d final : State) : Prop where
  step : Step p helpers s j t
  before : s.stage = .bound r d
  completed : t.stage = .observed r d final
  received : ∃ dest result, delivered p.form (pop s).core r result = true ∧
    AsyncGen.observe ((pop s).core.push .inspect) dest p.observer result = some t.core
  observer : after p r d = some final

def Ordered (p : Program) (helpers : Bool) (s : World) (jobs : List Job)
    (t : World) (r : Exit) (d final : State) : Prop :=
  ∃ lead j middle k rest a b c e,
    jobs = lead ++ j :: (middle ++ k :: rest) ∧
    Quiet p helpers s lead a ∧ BindStep p helpers a j b r d ∧
    Quiet p helpers b middle c ∧ InspectStep p helpers c k e r d final ∧
    Quiet p helpers e rest t

theorem ordered {r d final} (run : Runs (engine p helpers) s jobs t)
    (start : s.stage = .waiting) (done : t.stage = .observed r d final) :
    Ordered p helpers s jobs t r d final := by
  obtain ⟨lead,j,tail,a,b,trace,pre,first,change,rest⟩ :=
    first_change run (by rw [start,done]; intro impossible; cases impossible)
  have waiting : (pop a).stage = .waiting := pre.frame.2.trans start
  cases first.effects with
  | same _ eq => exact False.elim (change eq)
  | observed phase => rw [waiting] at phase; cases phase
  | @bound r₀ d₀ _ _ stored bound next =>
    obtain ⟨middle,k,remaining,c,e,trace',mid,second,change',lastRun⟩ :=
      first_change rest (by rw [stored,done]; intro impossible; cases impossible)
    have saved : (pop c).stage = .bound r₀ d₀ := mid.frame.2.trans stored
    cases second.effects with
    | same _ eq => exact False.elim (change' eq)
    | bound phase => rw [saved] at phase; cases phase
    | observed phase _ now sent host results =>
      have quiet := quiet_tail lastRun now
      have eq := (quiet.frame.2.trans now).symm.trans done
      cases eq
      rw [saved] at phase
      cases phase
      rw [trace,trace']
      exact ⟨lead,j,middle,k,remaining,a,b,c,e,rfl,pre,
        ⟨first,waiting,stored,bound,next⟩,mid,⟨second,saved,now,⟨_,_,sent,host⟩,results⟩,quiet⟩

end JsProof.Test262.AsyncForBinding
