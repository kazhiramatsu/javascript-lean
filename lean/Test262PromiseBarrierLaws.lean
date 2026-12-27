import Test262PromiseBarrierScript

/-!
Obligations on a full source execution and independent results for repeated calls, synchronous versus deferred aggregate rejections and a resolver throw converted into a single custom rejection. The marker returned by that reject handler is discarded by the combinator, while repeating a guarded call always returns undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
theorem duplicate_call {w : World} {i : Nat} {old : Answer}
    (prior : slot w.progress.now.slots i = some (some old))
    (f : File) (r : Bool) (v : Atom) :
    let logged := w.log (.invoke (.element i r) v)
    let trace := w.progress.record (.set i ⟨r,v⟩) w.progress.now .duplicate
    w.invoke f (.element i r) v = some ({logged with progress := trace},.undef) := by
  have same : (w.log (.invoke (.element i r) v)).progress.advance (.set i ⟨r,v⟩) =
      some (w.progress.record (.set i ⟨r,v⟩) w.progress.now .duplicate,.duplicate) :=
    Tape.advance_iff.mpr ⟨.duplicate _ prior,rfl⟩
  change (w.log (.invoke (.element i r) v)).trigger f (.set i ⟨r,v⟩) = _
  unfold World.trigger
  rw [same]
  rfl

theorem direct_sequence (w : World) (f : File) (r : Bool)
    (handler : f.handler = .sequence r) (n : Nat) :
    let logged := w.log (.invoke (.direct r) (.number n))
    let receipt : Receipt := ⟨.direct,r,.direct (.number n)⟩
    w.invoke f (.direct r) (.number n) = some (logged.credited receipt .none,.undef) := by
  have accepted : f.handler.accept ⟨.direct,r,.direct (.number n)⟩ = some (.none,[]) := by
    rw [handler]
    cases r <;> rfl
  unfold World.invoke
  dsimp only
  unfold World.deliver
  rw [accepted]
  rfl

theorem any_exits (f : File) (m : f.method = .any)
    (normal : f.handler ≠ .abrupt) (ys : List Answer) (i : Nat) (v : Answer) :
    f.payment .close ys = ⟨.aggregateThrow,true,.aggregate (ys.map Answer.value)⟩ ∧
    f.payment (.set i v) ys = ⟨.afterReturn,true,.aggregate (ys.map Answer.value)⟩ := by
  obtain ⟨method,h,_,_,_⟩ := f
  cases m
  cases h with
  | abrupt => exact False.elim (normal rfl)
  | _ => exact ⟨rfl,rfl⟩

theorem abrupt_exit (w : World) (f : File) (h : f.handler = .abrupt) (ys : List Answer) :
    let result := (w.log .failedResolve).credited ⟨.resolveThrow,true,.testError⟩ .none
    w.onSignal f .close (.publish ys) = some {result with assertions := result.assertions + 1} ∧
    f.reply .close (.publish ys) = .marker := by
  obtain ⟨m,handler,_,_,_⟩ := f
  cases h
  cases m <;> exact ⟨rfl,rfl⟩

def File.run (f : File) (helper : Helpers) : Option World :=
  if helper = f.helper then
    match f.execute with
    | some t => if t.assertions = 0 then none else some t
    | none => none
  else none

def File.check (f : File) (helper : Helpers) : Bool :=
  (f.run helper).isSome

structure File.Execution (f : File) (helper : Helpers) (t : World) : Prop where
  required : helper = f.helper
  evaluation : Evaluated f t
  observed : t.assertions ≠ 0

theorem File.run_iff {f : File} {helper : Helpers} {t : World} :
    f.run helper = some t ↔ f.Execution helper t := by
  constructor
  · intro h
    unfold run at h
    split at h
    · rename_i req
      cases p : f.execute with
      | none => rw [p] at h; cases h
      | some w =>
        rw [p] at h
        change (if w.assertions = 0 then none else some w) = some t at h
        cases obs : w.assertions with
        | zero => rw [obs] at h; cases h
        | succ n =>
          rw [obs] at h
          cases h
          exact ⟨req,execute_iff.mp p,by rw [obs]; intro impossible; cases impossible⟩
    · cases h
  · intro e
    unfold run
    rw [e.required,execute_iff.mpr e.evaluation]
    simp [e.observed]

theorem File.check_iff (f : File) (helper : Helpers) :
    f.check helper = true ↔ ∃ t, f.Execution helper t := by
  constructor
  · intro ok
    cases p : f.run helper with
    | none => simp [check,p] at ok
    | some t => exact ⟨t,run_iff.mp p⟩
  · rintro ⟨t,h⟩
    rw [check,run_iff.mpr h]
    rfl

theorem File.Execution.unique {f : File} {h k : Helpers} {t u : World}
    (x : f.Execution h t) (y : f.Execution k u) : h = k ∧ t = u :=
  ⟨x.required.trans y.required.symm,
    Option.some.inj ((execute_iff.mpr x.evaluation).symm.trans (execute_iff.mpr y.evaluation))⟩

structure File.Post (f : File) (helper : Helpers) (w : World) : Prop where
  required : helper = f.helper
  observed : w.assertions ≠ 0
  aligned : Aligned f w
  exact : (w.progress.now.remaining ≠ 0 ∧ deposits w.received = []) ∨
    (∃ ys : List Answer, deposits w.received = [f.payload ys] ∧
      w.progress.now.remaining = 0 ∧ w.progress.now.looping = false ∧
      w.progress.now.slots = ys.map some)

theorem File.Execution.post {f : File} {helper : Helpers} {w : World}
    (ok : f.Execution helper w) : f.Post helper w := by
  have a := ok.evaluation.aligned
  refine ⟨ok.required,ok.observed,a,?_⟩
  rw [a.paid]
  rcases a.tracked.exact with ⟨none,rem⟩|⟨ys,paid,facts⟩
  · rw [none]
    exact .inl ⟨rem,rfl⟩
  · rw [paid]
    exact .inr ⟨ys,rfl,facts⟩

end JsProof.Test262.PromiseBarrier
