import FlowClassSlotLinks

/-! A VM cut retains the store, receiver identity and surviving map.
    Losing a link is permanent, including after re-creating a property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

def sequenceOf (strict helper : Bool) := Flow.Thread.compile (step strict helper)

theorem sequence_iff {strict helper ss m t} :
    Move (sequenceOf strict helper (focus m) ss) m.heap t ↔ Steps strict helper m ss t := by
  constructor
  · intro ran
    induction ss generalizing m with
    | nil =>
      obtain ⟨eq,state⟩ := Flow.Runs.done_iff.mp ran
      cases t; cases eq; cases state
      exact .done _
    | cons x xs ih =>
      obtain ⟨n,start,tail⟩ := chain.mp ran
      exact .next (step_iff.mp start) (ih tail)
  · intro steps
    induction steps with
    | done => exact .done
    | next first _ ih => exact chain.mpr ⟨_,step_iff.mpr first,ih⟩

def Traced (strict helper : Bool) (m : Frame) (ss : List Statement) (t : Frame) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (sequenceOf strict helper (focus m) ss) m.heap)
    (Flow.VM.start (.done (focus t)) t.heap)

theorem trace_iff {strict helper m ss t} :
    Traced strict helper m ss t ↔ Steps strict helper m ss t :=
  Flow.VM.execution_iff.trans sequence_iff

theorem appended {strict helper m xs ys t} :
    Traced strict helper m (xs ++ ys) t ↔
      ∃ n, Traced strict helper m xs n ∧ Traced strict helper n ys t := by
  rw [Traced,sequenceOf,Flow.Thread.trace_append]
  constructor
  · rintro ⟨r,h,before,after⟩
    exact ⟨frame r h,before,after⟩
  · rintro ⟨n,before,after⟩
    exact ⟨focus n,n.heap,before,after⟩

theorem permanent {strict helper m ss t} (trace : Traced strict helper m ss t)
    (name : String) (lost : ∀ l ∈ m.links, (l.name == name) = false)
    (x : DescriptorScripts.Expr) (h : Store) :
    t.id = m.id ∧ Runs machine (push t.id t.links (.assign name x)) h () h := by
  have ran := trace_iff.mp trace
  refine ⟨ran.identity,disconnected ?_ _ _ _⟩
  intro l mem
  clear trace
  induction ran with
  | done => exact lost l mem
  | next one _ ih => exact ih (fun l keep => lost l (one.no_new_links keep)) mem

end JsProof.Test262.ArgumentScripts.MapFlow
