import Test262AsyncDelta

/-! Compositional preservation by the existing Promise, expression, async
    body, cleanup and top-level script interpreters. The conclusions cover
    every successful evaluator call. A modelled throw counts as a successful
    call returning an abrupt completion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
variable {s t : Runtime} {arg v : Value} {x : Expr} {id : Nat} {code : List Instruction}

theorem Segment.fromStore {name : String} (h : s.store name v = some t) : Segment s t := by
  unfold Runtime.store at h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  exact bindVar _ _ _

theorem Segment.fromEval (h : s.eval arg x = some (v,t)) : Segment s t := by
  cases x with
  | lit d => rw [Runtime.eval] at h; cases h; exact refl _
  | localArg => rw [Runtime.eval] at h; cases h; exact refl _
  | read name =>
    rw [Runtime.eval] at h
    obtain ⟨_,_,h⟩ := bind_some h
    cases h
    exact refl _
  | newObject => rw [Runtime.eval] at h; cases h; exact object _
  | testError => rw [Runtime.eval] at h; cases h; exact object _

theorem Segment.fromEffect {op : Effect} {thrown : Option Value}
    (h : s.effect arg op = some (thrown,t)) : Segment s t := by
  cases op with
  | report x =>
    rw [Runtime.effect] at h
    obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
    cases h
    exact (fromEval read).trans (report _ _)
  | assign name x =>
    rw [Runtime.effect] at h
    obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
    obtain ⟨_,written,h⟩ := bind_some h
    cases h
    exact (fromEval read).trans (fromStore written)
  | check same lhs rhs =>
    rw [Runtime.effect] at h
    obtain ⟨⟨a,_⟩,left,h⟩ := bind_some h
    obtain ⟨⟨b,_⟩,right,h⟩ := bind_some h
    have before := (fromEval left).trans (fromEval right)
    dsimp only at h
    split at h
    · cases h; exact before.trans (push _ (.check true) rfl rfl)
    · cases h; exact before.trans (failure _)

theorem Segment.fromExecutor {ops : List Executor}
    (h : executor id arg s ops = some t) : Segment s t := by
  induction ops generalizing s with
  | nil => rw [executor] at h; cases h; exact refl _
  | cons op ops ih =>
    cases op with
    | raise x =>
      rw [executor] at h
      obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
      exact (fromEval read).trans (settle h)
    | call reject x save =>
      rw [executor] at h
      obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
      obtain ⟨u,done,h⟩ := bind_some h
      have result := (fromEval read).trans (settle done)
      cases save with
      | none => exact result.trans (ih h)
      | some name =>
        obtain ⟨_,record,h⟩ := bind_some h
        exact (result.trans (fromStore record)).trans (ih h)

theorem Segment.fromNew {r : Outcome}
    (h : (s.alloc.settle s.promises.fresh r >>= fun w => some (s.promises.fresh,w)) =
      some (id,t)) : Segment s t := by
  obtain ⟨_,done,h⟩ := bind_some h
  cases h
  exact (alloc _).trans (settle done)

theorem Segment.fromStart {input : Start}
    (h : start s arg input = some (id,t)) : Segment s t := by
  cases input with
  | existing name =>
    rw [start] at h
    obtain ⟨val,_,h⟩ := bind_some h
    cases val <;> cases h
    exact refl _
  | resolve x =>
    rw [start] at h
    obtain ⟨⟨val,_⟩,read,h⟩ := bind_some h
    cases val with
    | promise k => cases h; exact fromEval read
    | _ => exact (fromEval read).trans (fromNew h)
  | reject x =>
    rw [start] at h
    obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
    exact (fromEval read).trans (fromNew h)
  | construct ops =>
    rw [start] at h
    obtain ⟨_,run,h⟩ := bind_some h
    cases h
    exact (alloc _).trans (fromExecutor run)

theorem Segment.fromSegment {fallback : Outcome} {stop : Stop}
    (h : segment arg fallback s code = some (stop,t)) : Segment s t := by
  induction code generalizing s with
  | nil => rw [segment] at h; cases h; exact refl _
  | cons op ops ih =>
    cases op with
    | effect op =>
      rw [segment] at h
      obtain ⟨⟨thrown,_⟩,run,h⟩ := bind_some h
      cases thrown with
      | some e => cases h; exact fromEffect run
      | none => exact (fromEffect run).trans (ih h)
    | exit reject x =>
      rw [segment] at h
      obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
      cases h
      exact fromEval read
    | pause mode input => rw [segment] at h; cases h; exact refl _

variable {f : Frame} {mode : Mode} {input : Start} {stop : Stop} {r : Outcome}

theorem Segment.fromSuspend (h : suspend f s mode input code = some t) : Segment s t := by
  unfold suspend at h
  obtain ⟨⟨k,_⟩,ready,h⟩ := bind_some h
  have logged := (fromStart ready).trans (push _ (.pause f.dest k) rfl rfl)
  exact logged.trans (subscribe h)

theorem Segment.fromFinish (h : finish f s stop = some t) : Segment s t := by
  cases stop with
  | finish r => exact settle h
  | suspend mode input rest => exact fromSuspend h

theorem Segment.fromComplete (h : complete f s stop = some t) : Segment s t := by
  cases stop with
  | suspend mode input rest => exact fromSuspend h
  | finish result =>
    rw [complete] at h
    cases clean : f.cleanup with
    | none => rw [clean] at h; exact settle h
    | some cleanup =>
      rw [clean] at h
      obtain ⟨⟨_,_⟩,ran,h⟩ := bind_some h
      exact (fromSegment ran).trans (fromFinish h)

theorem Segment.fromExecute (h : execute f s code = some t) : Segment s t := by
  unfold execute at h
  obtain ⟨⟨_,_⟩,run,h⟩ := bind_some h
  exact (fromSegment run).trans (fromComplete h)

theorem Segment.fromEnter {body : Body} (h : enter id arg s body = some t) :
    Segment s t := by
  unfold enter at h
  exact fromExecute h

theorem Segment.fromResume (h : resume f s mode code r = some t) : Segment s t := by
  cases r with
  | rejected reason => exact fromComplete (f := f) (stop := .finish (.rejected reason)) h
  | fulfilled value =>
    cases mode with
    | discard => exact fromExecute h
    | ret => exact fromComplete (f := f) (stop := .finish (.fulfilled value)) h
    | raise => exact fromComplete (f := f) (stop := .finish (.rejected value)) h

theorem Segment.fromHandle {handler : Handler}
    (h : handle id s r arg handler = some t) : Segment s t := by
  cases handler with
  | absent => exact settle h
  | done => exact (report _ _).trans (settle h)
  | callback body => exact fromEnter h

theorem Segment.fromJob {j : Job Reaction} (h : runJob s j = some t) : Segment s t := by
  obtain ⟨k,result⟩ := j
  cases k with
  | link dest pair =>
    cases result <;> rw [runJob] at h <;>
      exact (push s (.link _ _) rfl rfl).trans (fromHandle h)
  | resume frame kind rest =>
    rw [runJob] at h
    exact (push _ (.resume _ _) rfl rfl).trans (fromResume h)

theorem Segment.fromInvoke {head : Head} (h : invoke s head = some (id,t)) : Segment s t := by
  cases head with
  | start x => exact fromStart h
  | asyncCall body =>
    rw [invoke] at h
    obtain ⟨_,entering,h⟩ := bind_some h
    cases h
    exact ((alloc _).trans (push _ (.start _) rfl rfl)).trans (fromEnter entering)

theorem Segment.fromChain {out : Nat} {links : List Pair}
    (h : chain s id links = some (out,t)) : Segment s t := by
  induction links generalizing s id with
  | nil => rw [chain] at h; cases h; exact refl _
  | cons pair rest ih =>
    rw [chain] at h
    obtain ⟨_,link,h⟩ := bind_some h
    exact ((alloc _).trans (subscribe link)).trans (ih h)

theorem Segment.fromScript {m : Main} {commands : List Statement}
    (h : scriptRun s commands = some (m,t)) : Segment s t := by
  induction commands generalizing s with
  | nil => rw [scriptRun] at h; cases h; exact refl _
  | cons command rest ih =>
    cases command with
    | init name x =>
      rw [scriptRun] at h
      obtain ⟨⟨value,_⟩,read,h⟩ := bind_some h
      exact ((fromEval read).trans (bindVar _ name value)).trans (ih h)
    | effect op =>
      rw [scriptRun] at h
      obtain ⟨⟨thrown,_⟩,run,h⟩ := bind_some h
      cases thrown with
      | some e => cases h; exact fromEffect run
      | none => exact (fromEffect run).trans (ih h)
    | raise x =>
      rw [scriptRun] at h
      obtain ⟨⟨_,_⟩,read,h⟩ := bind_some h
      cases h
      exact fromEval read
    | chain head links save =>
      rw [scriptRun] at h
      obtain ⟨⟨_,_⟩,init,h⟩ := bind_some h
      obtain ⟨⟨out,_⟩,link,h⟩ := bind_some h
      have before := (fromInvoke init).trans (fromChain link)
      cases save with
      | none => exact before.trans (ih h)
      | some name => exact (before.trans (bindVar _ name (.promise out))).trans (ih h)

end JsProof.Test262.Async
