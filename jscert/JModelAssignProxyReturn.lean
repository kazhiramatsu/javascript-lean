import JModelAssignProxyWalk

/-! Identify a normal key list with the exact earlier store or the
keys from list evaluation. A counting trap increments before making
the list and the descriptor log remains untouched at this point. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}
open Test262.ProxyAssignments (materialize increment returned)
variable {ks : List Key} {vs : List KeyTerm} {body : KeysTrap}

theorem log_kept (vs h) : (materialize h vs).2.extra.log = h.extra.log := by
  induction vs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | text => exact ih h
    | symbol => exact ih {h with extra := {h.extra with fresh := h.extra.fresh + 1}}

theorem count_kept (vs h) : (materialize h vs).2.extra.count = h.extra.count := by
  induction vs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | text => exact ih h
    | symbol => exact ih {h with extra := {h.extra with fresh := h.extra.fresh + 1}}

def Listed (h : Realm) (x : KeyResult) (ks : List Key) (t : Realm) :=
  match x with
  | .stored => h.extra.keys = some ks ∧ h = t
  | .listed vs => Runs machine (list vs) h ks t

theorem returned_iff {x} : returned h x = (.normal ks,t) ↔ Listed h x ks t := by
  cases x with
  | stored =>
    rw [returned,Listed]
    cases h.extra.keys with
    | none =>
      constructor
      · intro bad; cases bad
      · rintro ⟨bad,_⟩; cases bad
    | some =>
      constructor
      · intro hit; cases hit; exact ⟨rfl,rfl⟩
      · rintro ⟨eq,rfl⟩; cases eq; rfl
  | listed vs =>
    rw [returned,Listed,runs_iff,materialized]
    cases materialize h vs with
    | mk vals u => constructor <;> intro eq <;> cases eq <;> rfl

theorem changes {x} (seen : Listed h x ks t) :
    t.extra.log = h.extra.log ∧ t.extra.count = h.extra.count := by
  cases x with
  | stored => cases seen.2; exact ⟨rfl,rfl⟩
  | listed vs =>
    rw [Listed,runs_iff,materialized] at seen
    have count := count_kept vs h
    have log := log_kept vs h
    rw [Option.some.inj seen] at count log
    exact ⟨log,count⟩

def Supplied (h : Realm) (body : KeysTrap) (ks : List Key) (t : Realm) :=
  ∃ flag x u, body = .result flag x ∧ Listed u x ks t ∧
    t.extra.log = h.extra.log ∧
    ((flag = false ∧ u = h ∧ t.extra.count = h.extra.count) ∨
      (flag = true ∧ increment h = some u ∧
       ∃ n, h.extra.count = some n ∧ n < 2^53 ∧ t.extra.count = some (n+1)))

theorem supplied (ran : KeysTrap.run h body = (.normal ks,t)) :
    Supplied h body ks t := by
  cases body with
  | raise => cases ran
  | result flag x =>
    cases flag with
    | false =>
      have listed : Listed h x ks t := returned_iff.mp ran
      exact ⟨_,_,_,rfl,listed,(changes listed).1,.inl ⟨rfl,rfl,(changes listed).2⟩⟩
    | true =>
      rw [KeysTrap.run] at ran
      cases step : increment h with
      | none => rw [step] at ran; cases ran
      | some u =>
        rw [step] at ran
        have listed : Listed u x ks t := returned_iff.mp ran
        obtain ⟨log,count⟩ := changes listed
        rw [increment] at step
        cases num : h.extra.count with
        | none => rw [num] at step; cases step
        | some n =>
          have val := step
          rw [num] at step
          dsimp only [guard,Option.bind_eq_bind,Option.bind_some] at step
          by_cases valid : n < 2^53
          · rw [ite_eq_left valid] at step; cases step
            exact ⟨_,_,_,rfl,listed,log,.inr ⟨rfl,val,n,num,valid,count⟩⟩
          · rw [ite_eq_right valid] at step; cases step

end JsProof.JSCert.Registered.ProxyCopy
