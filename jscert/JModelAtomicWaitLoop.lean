import JModelAtomicEvents

/-!
Run the actual assertions after the coercions. A probe that would wait
cannot succeed with a blocked continuation. Every probe that passes this
test also works with an arbitrary later implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.WaitEvents
open Test262 Test262.AtomicWaitGate
open Flow.Linear (Code)
open AsyncMachine (Ends)
variable {S : Type} {s t : S} {mark : Record S} {ctx : Context}
  {p : Probe} {ps : List Probe}

def verify (p : Probe) (reply : Outcome) : Code S Unit :=
  Flow.Linear.insist (p.expected.agrees reply) (.done ())

def trial (ctx : Context) (mark : Record S) (k : ResumePlan S) (p : Probe) : Code S Unit :=
  Flow.Linear.insist (p.valid ctx) <|
    (execute (p.call.route ctx.layout ctx.defs) mark k).bind (verify p)

def blocked : ResumePlan S := fun _ => .blocked "would enter the wait queue"

theorem trial_ok (ok : p.Checked ctx) (mark : Record S) (k : ResumePlan S) (s : S) :
    Ends (trial ctx mark k p) s () ((p.history ctx).foldl mark s) :=
  AsyncMachine.checked.mpr ⟨ok.1,AsyncMachine.bind.mpr
    ⟨_,_,stopped_iff.mp ok.2 S mark k s,AsyncMachine.checked.mpr
      ⟨agrees_iff.mpr rfl,AsyncMachine.relation.mpr .done⟩⟩⟩

theorem trial_blocked (run : Ends (trial ctx mark blocked p) s () t) : p.Checked ctx := by
  obtain ⟨valid,core⟩ := AsyncMachine.checked.mp run
  obtain ⟨value,u,call,post⟩ := AsyncMachine.bind.mp core
  have actual := agrees_iff.mp (AsyncMachine.checked.mp post).1
  have next := dispatch.mp call
  refine ⟨valid,route_iff.mp ?_⟩
  rw [Probe.history]
  cases route : p.call.route ctx.layout ctx.defs with
  | mk kind log =>
    rw [route] at next
    cases kind with
    | pending op => cases AsyncMachine.relation.mp next
    | done a =>
      have saw := (Flow.Runs.done_iff.mp (AsyncMachine.relation.mp next)).1
      cases Answer.injective (saw.trans actual)
      rfl

def loop (ctx : Context) (mark : Record S) (k : ResumePlan S) :=
  Flow.Series.compile (trial ctx mark k)

theorem run_all (ok : ∀ p ∈ ps, p.Checked ctx) (mark : Record S) (k : ResumePlan S) (s : S) :
    Ends (loop ctx mark k ps) s () ((history ctx ps).foldl mark s) := by
  induction ps generalizing s with
  | nil => exact AsyncMachine.relation.mpr .done
  | cons p ps ih =>
    rw [history,List.flatMap_cons,folded]
    exact AsyncMachine.bind.mpr ⟨_,_,trial_ok (ok p (.head _)) mark k s,
      ih (fun _ mem => ok _ (.tail _ mem)) _⟩

theorem refuses_wait (run : Ends (loop ctx mark blocked ps) s () t) :
    ∀ p ∈ ps, p.Checked ctx := by
  induction ps generalizing s with
  | nil =>
    intro p mem
    cases mem
  | cons p ps ih =>
    obtain ⟨⟨⟩,u,first,tail⟩ := AsyncMachine.bind.mp run
    intro q mem
    cases mem with
    | head => exact trial_blocked first
    | tail _ more => exact ih tail q more

theorem cut {left right : List Probe} (ok : ∀ p ∈ left ++ right, p.Checked ctx)
    (mark : Record S) (k : ResumePlan S) (s : S) :
    let mid := (history ctx left).foldl mark s
    Ends (loop ctx mark k left) s () mid ∧
    Ends (loop ctx mark k right) mid () ((history ctx (left ++ right)).foldl mark s) := by
  have one := run_all (ps := left) (fun p mem => ok p (List.mem_append_left _ mem)) mark k s
  have both := run_all ok mark k s
  obtain ⟨u,before,after⟩ := Flow.Series.append.mp (AsyncMachine.relation.mp both)
  cases (AsyncMachine.unique one (AsyncMachine.relation.mpr before)).2
  exact ⟨one,AsyncMachine.relation.mpr after⟩

end JsProof.JSCert.Registered.WaitEvents
