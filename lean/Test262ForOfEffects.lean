import Test262ForOfMachine

/-!
Every completed for-of has exactly a prefix of continuing steps and
one final pull. Only a non-continuing body completion after a successful
pull can execute IteratorClose. Source-specific heads cannot throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
variable {S : Type}

/-- A prefix consists entirely of pulls followed by continuing
iterations. There is no return lookup anywhere in this prefix. -/
inductive Prefix (m : Engine S) (labels : List String) :
    Nat → Scalar → S → Scalar → S → Prop
  | zero : Prefix m labels 0 v s v s
  | more : m.pull s = (.item item,t) → m.body item t = (e,u) →
      e.continues labels = true → Prefix m labels n (e.carried v) u w z →
      Prefix m labels (n+1) v s w z

/-- The last pull determines the only possible closing operation. -/
def Last (m : Engine S) (labels : List String) (v : Scalar) (s : S)
    (r : Final S) : Prop :=
  match r.why with
  | .exhausted => m.pull s = (.done,r.state) ∧ r.exit = .normal (some v)
  | .protocol err => m.pull s = (.failed err,r.state) ∧ r.exit = .raised err
  | .closed pending => ∃ x t e u,
    m.pull s = (.item x,t) ∧ m.body x t = (e,u) ∧ e.continues labels = false ∧
    pending = e.fill (some v) ∧ m.cleanup.close pending u = (r.exit,r.state)

variable {m : Engine S} {labels : List String} {n : Nat}
  {v : Scalar} {s t : S} {r : Final S}

theorem no_close_done (labels : List String) (v : Scalar)
    (pull : m.pull s = (.done,t)) :
    m.step labels v s = .halt ⟨.exhausted,.normal (some v),t⟩ := by
  rw [Engine.step,pull]

theorem no_close_failure (labels : List String) (v : Scalar) {err}
    (pull : m.pull s = (.failed err,t)) :
    m.step labels v s = .halt ⟨.protocol err,.raised err,t⟩ := by
  rw [Engine.step,pull]

theorem body_step {x e u} (labels : List String) (v : Scalar)
    (pull : m.pull s = (.item x,t)) (ran : m.body x t = (e,u)) :
    m.step labels v s = m.after labels v e u := by
  rw [Engine.step,pull]
  change m.after labels v (m.body x t).1 (m.body x t).2 = _
  rw [ran]

theorem continued {x e u} (v : Scalar)
    (pull : m.pull s = (.item x,t)) (ran : m.body x t = (e,u))
    (again : e.continues labels = true) :
    m.step labels v s = .more (e.carried v) u := by
  rw [body_step labels v pull ran,Engine.after,again]
  rfl

theorem closed {x e u} (v : Scalar)
    (pull : m.pull s = (.item x,t)) (ran : m.body x t = (e,u))
    (done : e.continues labels = false) :
    let pending := e.fill (some v)
    let (result,z) := m.cleanup.close pending u
    m.step labels v s = .halt ⟨.closed pending,result,z⟩ := by
  rw [body_step labels v pull ran,Engine.after,done]
  rfl

theorem last_iff : m.step labels v s = .halt r ↔ Last m labels v s r := by
  constructor
  · intro stop
    cases pull : m.pull s with
    | mk out t =>
      cases out with
      | done =>
        cases (no_close_done labels v pull).symm.trans stop
        exact ⟨pull,rfl⟩
      | failed err =>
        cases (no_close_failure labels v pull).symm.trans stop
        exact ⟨pull,rfl⟩
      | item x =>
        cases ran : m.body x t with
        | mk e u =>
          cases done : e.continues labels with
          | true => cases (continued v pull ran done).symm.trans stop
          | false =>
            have h := closed v pull ran done
            cases h.symm.trans stop
            exact ⟨x,t,e,u,pull,ran,done,rfl,rfl⟩
  · cases r with
    | mk why out z =>
      cases why with
      | exhausted =>
        rintro ⟨pull,result⟩
        dsimp only at result
        rw [no_close_done labels v pull,result]
      | protocol err =>
        rintro ⟨pull,result⟩
        dsimp only at result
        rw [no_close_failure labels v pull,result]
      | closed pending =>
        rintro ⟨x,t,e,u,pull,ran,done,eq,close⟩
        subst pending
        have h := closed v pull ran done
        dsimp only at h close
        rw [close] at h
        exact h

theorem Execution.effects (x : Execution m labels n v s r) :
    ∃ k w z, n = k+1 ∧ Prefix m labels k v s w z ∧ Last m labels w z r := by
  induction x with
  | halt one => exact ⟨0,_,_,rfl,.zero,last_iff.mp one⟩
  | @more v s y mid k rest step _ ih =>
    obtain ⟨i,value,z,total,pre,fin⟩ := ih
    cases pull : m.pull s with
    | mk result t =>
      cases result with
      | done => cases (no_close_done labels v pull).symm.trans step
      | failed e => cases (no_close_failure labels v pull).symm.trans step
      | item a =>
        cases ran : m.body a t with
        | mk e u =>
          cases done : e.continues labels with
          | false =>
            have h := closed v pull ran done
            cases h.symm.trans step
          | true =>
            cases (continued v pull ran done).symm.trans step
            exact ⟨i+1,value,z,congrArg Nat.succ total,.more pull ran done pre,fin⟩


theorem execution_of_effects {k w z}
    (pre : Prefix m labels k v s w z) (fin : Last m labels w z r) :
    Execution m labels (k+1) v s r := by
  induction pre with
  | zero => exact .halt (last_iff.mpr fin)
  | more pull ran done _ ih => exact .more (continued _ pull ran done) (ih fin)

theorem execution_iff :
    Execution m labels n v s r ↔
      ∃ k w z, n = k+1 ∧ Prefix m labels k v s w z ∧ Last m labels w z r := by
  refine ⟨Execution.effects,?_⟩
  rintro ⟨_,_,_,rfl,pre,fin⟩
  exact execution_of_effects pre fin

theorem Execution.suppression (h : Execution m labels n v s r) {error}
    (pending : r.why = .closed (.raised error)) :
    r.exit = .raised error ∧
    ∃ k w z a b x, n = k+1 ∧ Prefix m labels k v s w z ∧
      m.pull z = (.item x,a) ∧ m.body x a = (.raised error,b) ∧
      r.state = (m.cleanup.close blank b).2 := by
  obtain ⟨k,w,z,size,pre,last⟩ := h.effects
  rw [Last,pending] at last
  obtain ⟨x,a,e,b,pull,body,_,eq,closed⟩ := last
  have raised : e = .raised error := by
    cases e with
    | raised f => exact eq.symm
    | stop label slot | next label slot | normal slot => cases slot <;> cases eq
    | leave => cases eq
  subst e
  have out := (pending_throw m.cleanup b error).symm.trans closed
  have same := close_frame m.cleanup b (.raised error) blank
  rw [closed] at same
  exact ⟨(congrArg Prod.fst out).symm,k,w,z,a,b,x,size,pre,pull,body,same⟩

end JsProof.Test262.ForOf
