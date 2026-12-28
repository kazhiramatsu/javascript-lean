import Test262ForInReturnFlow

/-!
The stopping body is included in the unique visited-key list.
Each Trace counts exactly the internal steps needed before stopping.
A completed normal walk is recovered by returning empty at every visit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInReturn
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open JsProof.Objects.ForIn (Step Cursor step step_iff start unpack)
open ForOf (Scalar Exit)
variable {S : Type} {act : Body S} {labels : List String} {h : Heap S} {c : Cursor}
  {out : Outcome S} {n fuel : Nat} {prior : Scalar}

theorem Trace.unseen (w : Trace act labels n prior h c out) :
    ∀ q ∈ out.keys, q ∉ c.seen := by
  induction w with
  | done => intro q mem; cases mem
  | skip first _ ih => exact fun q mem known => ih q mem (first.skip_monotone known)
  | stop first _ _ =>
    intro q mem
    cases mem with
    | head => exact first.fresh.1
    | tail _ more => cases more
  | more first _ _ _ ih =>
    intro q mem
    cases mem with
    | head => exact first.fresh.1
    | tail _ later =>
      intro known
      apply ih q later
      rw [first.fresh.2]
      exact .tail _ known

theorem Trace.once (w : Trace act labels n prior h c out) : out.keys.Nodup := by
  induction w with
  | done => exact .nil
  | skip _ _ ih => exact ih
  | stop => exact List.nodup_cons.mpr ⟨(fun mem => by cases mem),.nil⟩
  | more first _ _ tail ih =>
    refine List.nodup_cons.mpr ⟨fun later => tail.unseen _ later ?_,ih⟩
    rw [first.fresh.2]
    exact .head _

theorem Trace.short (w : Trace act labels n prior h c out) (small : fuel < n) :
    run act labels fuel prior h c = none := by
  induction w generalizing fuel with
  | done | stop =>
    cases fuel with
    | zero => rfl
    | succ n => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ small))
  | skip first _ ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      rw [run,first.run]
      exact ih (Nat.lt_of_succ_lt_succ small)
  | more first body again _ ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      rw [run,first.run]
      dsimp only [Bind.bind,Option.bind]
      rw [body]
      dsimp only
      rw [again,ih (Nat.lt_of_succ_lt_succ small)]
      rfl

theorem Trace.exact (w : Trace act labels n prior h c out) :
    run act labels fuel prior h c = some out ↔ n ≤ fuel := by
  constructor
  · intro yes
    apply Nat.le_of_not_gt
    intro bad
    rw [w.short bad] at yes
    cases yes
  · intro enough
    exact run_iff.mpr ⟨_,enough,w⟩

def continuing (f : Objects.ForIn.Body S) : Body S := fun k h => do
  pure (.normal none,← f k h)

theorem from_walk {f : Objects.ForIn.Body S} {ks t}
    (walk : Objects.ForIn.Walk f h c ks t) (labels : List String) (v : Scalar) :
    ∃ n, Trace (continuing f) labels n v h c ⟨ks,.normal (some v),t⟩ := by
  induction walk with
  | done final => exact ⟨1,.done final⟩
  | skip first _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.skip first tail⟩
  | emit first body _ ih =>
    obtain ⟨n,tail⟩ := ih
    exact ⟨n+1,.more first (e := .normal none)
      (by rw [continuing,body]; rfl) rfl tail⟩

end JsProof.Test262.ForInReturn
