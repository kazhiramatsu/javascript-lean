import FlowProfileTick

/-! For every profile, compare the complete scan with the shared
Test262 semantics. A remaining window of size n suffices even when a
callback terminates early. No fixed search bound is assumed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Profile
open Observation (exit record)
open Objects (Completion Outcome)
open Objects.ArrayCallback (Ops Progress Control Event Trail Tick nextStep)

variable {S : Type} {ops : Ops S} {q : Objects.ArrayCallback.Loop S}
  {r : Input} {h : Store S} {p : Progress} {pos : Nat}

theorem scan (q : Objects.ArrayCallback.Loop S) (h : Store S) (log : List Event)
    (p : Progress) (pos count : Nat) (window : pos + count = q.length) :
    Corresponds (machine q.ops) ⟨h,log⟩
      (Algorithm.scan (hooks q.ops) (view q) p pos count) (q.scan h p pos count) (finish log) := by
  induction count generalizing h log p pos with
  | zero =>
    have past : ¬ pos < q.length := Nat.not_lt_of_ge (Nat.le_of_eq window.symm)
    rw [Algorithm.scan,Objects.ArrayCallback.Loop.scan,ite_eq_right past,
      show (view q).finish p = q.finish p from rfl]
    cases q.finish p <;> exact .pure rfl
  | succ n ih =>
    have inside : pos < q.length := by
      rw [← window]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    rw [Algorithm.scan,Objects.ArrayCallback.Loop.scan,ite_eq_left inside,Algorithm.bind]
    apply (tick q h log p pos).bind
    rintro ⟨ev,result,u⟩ _
    cases result with
    | throwValue | typeError => exact .pure rfl
    | normal ctrl =>
      cases ctrl with
      | stop => exact .pure rfl
      | more next =>
        have rest := ih u (ev :: log) next (pos+1) (by rw [Nat.succ_add]; exact window)
        exact rest.map fun tr _ => prepend log ev tr

/-- The window is taken from the actual preparation on the same heap. -/
def window (ops : Ops S) (h : Store S) (r : Input) : Nat :=
  match Objects.ArrayCallback.prepare ops h r with
  | some (.normal q,_) => q.length
  | _ => 0

def reference (ops : Ops S) (h : Store S) (r : Input) :=
  Objects.ArrayCallback.run ops h r (window ops h r)

theorem reference_iff {tr : Trail S} :
    reference ops h r = some tr ↔ Objects.ArrayCallback.Executes ops h r tr := by
  rw [reference,Objects.ArrayCallback.run_iff]
  refine ⟨And.left,fun ran => ⟨ran,?_⟩⟩
  cases ran with
  | typeError | thrown => exact Nat.zero_le _
  | ready seen visited =>
    rw [window,seen]
    exact visited.bound

theorem program (ops : Ops S) (h : Store S) (r : Input) (log : List Event) :
    Corresponds (machine ops) ⟨h,log⟩
      (Algorithm.execute (hooks ops) r) (reference ops h r) (finish log) := by
  rw [Algorithm.execute,Algorithm.bind,reference,Objects.ArrayCallback.run]
  apply (prepare ops h r log).bind
  rintro ⟨res,u⟩ seen
  cases res with
  | typeError | throwValue => exact .pure rfl
  | normal q =>
    have limit : window ops h r = q.length := by rw [window,seen]
    rw [limit,← prepared_ops seen]
    exact scan q u log q.begin 0 q.length (Nat.zero_add _)

theorem runs_iff {log : List Event} {out : Reply} {t : State S} :
    Runs (machine ops) (Algorithm.execute (hooks ops) r) ⟨h,log⟩ out t ↔
      ∃ tr, Objects.ArrayCallback.Executes ops h r tr ∧ finish log tr = (out,t) := by
  rw [(program ops h r log).runs_iff]
  constructor
  · rintro ⟨tr,seen,eq⟩
    exact ⟨tr,reference_iff.mp seen,eq⟩
  · rintro ⟨tr,seen,eq⟩
    exact ⟨tr,reference_iff.mpr seen,eq⟩

end JsProof.Flow.Callback.Profile
