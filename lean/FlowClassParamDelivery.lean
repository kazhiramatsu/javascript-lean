import FlowClassParamPost

/-! Leave the frame only when the ordinary body returns, the expected
    exception is caught, or the invocation suspends without a resume. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def leave (es : List Event) : Code (List Event) :=
  .read fun e => .write (outer e.globals) (.done es)

theorem leave_iff {e es seen t} :
    Runs machine (leave es) e seen t ↔ es = seen ∧ outer e.globals = t :=
  Flow.Linear.runs_iff.trans
    ⟨(fun h => by change some (es,outer e.globals) = _ at h; cases h; exact ⟨rfl,rfl⟩),
      fun ⟨eq,state⟩ => by cases eq; cases state; rfl⟩

def evaluateBody (p : Program) := (body p.body).bind leave

theorem evaluated_iff {p e es t} :
    Runs machine (evaluateBody p) e es t ↔ ∃ u, Ran e p.body es u ∧ outer u.globals = t := by
  rw [evaluateBody,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨first,u,yes,endCall⟩
    obtain ⟨rfl,eq⟩ := leave_iff.mp endCall
    exact ⟨u,body_iff.mp yes,eq⟩
  · rintro ⟨u,h,eq⟩
    exact ⟨es,u,body_iff.mpr h,leave_iff.mpr ⟨rfl,eq⟩⟩

def deliver (p : Program) : Launch → Code (List Event)
  | .failed kind _ => insist (decide (p.call.catches = some kind)) (leave [.caught kind])
  | .entered _ => insist (decide (p.call.catches = none ∧ p.call.resume = false)) (evaluateBody p)
  | .suspended _ => insist (decide (p.call.catches = none))
    (if p.call.resume then evaluateBody p else leave [])

theorem delivered_iff {p l es t} :
    Runs machine (deliver p l) (frame l) es t ↔
      ∃ gs, Delivered p l es gs ∧ outer gs = t := by
  constructor
  · intro h
    cases l with
    | failed kind e =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,leave_iff] at h
      obtain ⟨caught,rfl,eq⟩ := h
      exact ⟨_,.caught caught,eq⟩
    | entered e =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,evaluated_iff] at h
      obtain ⟨⟨nc,nr⟩,u,run,eq⟩ := h
      exact ⟨_,.ordinary nc nr run,eq⟩
    | suspended e =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq] at h
      cases resume : p.call.resume with
      | false =>
        rw [ite_eq_right (by rw [resume]; exact fun h => nomatch h),leave_iff] at h
        obtain ⟨nc,rfl,eq⟩ := h
        exact ⟨_,.paused nc resume,eq⟩
      | true =>
        rw [ite_eq_left resume,evaluated_iff] at h
        obtain ⟨nc,u,run,eq⟩ := h
        exact ⟨_,.resumed nc resume run,eq⟩
  · rintro ⟨gs,h,rfl⟩
    cases h with
    | caught kind =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,leave_iff]
      exact ⟨kind,rfl,rfl⟩
    | ordinary nc nr body =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,evaluated_iff]
      exact ⟨⟨nc,nr⟩,_,body,rfl⟩
    | paused nc nr =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,nr]
      exact ⟨nc,leave_iff.mpr ⟨rfl,rfl⟩⟩
    | resumed nc nr body =>
      rw [deliver,Flow.Linear.insisting,decide_eq_true_eq,ite_eq_left nr,evaluated_iff]
      exact ⟨nc,_,body,rfl⟩

end JsProof.Test262.Defaults.ParameterFlow
