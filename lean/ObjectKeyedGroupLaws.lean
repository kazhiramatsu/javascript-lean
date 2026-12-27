import ObjectKeyedGroupRules

/-!
Every sufficient execution budget yields the same groups and post-call
heap. The completion origin and close obligation do not depend on the
identity of a thrown object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Groups
open Constructor (Reason)
open Assignment.Closing (Closed close_iff invoke returnKey)
variable {mode : Mode} {S : Type} {ops : Methods S} {req : Request}
  {h t : Heap S} {f g : Frame mode} {v k : Value} {it cb : ObjectId}
  {out : End S mode} {n : Nat}

theorem run_sound (ok : run req ops n h f = some out) : Runs req ops h f out := by
  induction n generalizing h f with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases hit : stopped f.stage with
    | some pair =>
      rw [hit] at ok
      cases pair
      cases ok
      apply Runs.done
      cases stage : f.stage <;> rw [stage] at hit <;> cases hit
      rfl
    | none =>
      rw [hit] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (tick_iff.mp one) (ih rest)

theorem Runs.complete (ok : Runs req ops h f out) :
    ∃ bound, ∀ n, bound ≤ n → run req ops n h f = some out := by
  induction ok with
  | done stage =>
    refine ⟨1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ _ => rw [run,stage];rfl
  | @more out h f t g one _ ih =>
    obtain ⟨bound,replay⟩ := ih
    refine ⟨bound+1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ n =>
      have hit : stopped f.stage = none := by
        unfold Step at one
        cases eq : f.stage <;> first | rfl | rw [eq] at one;cases one
      rw [run,hit]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,replay n (Nat.le_of_succ_le_succ le)⟩

theorem Runs.unique {other : End S mode} (a : Runs req ops h f out) (b : Runs req ops h f other) :
    out = other := by
  obtain ⟨n,one⟩ := a.complete
  obtain ⟨m,two⟩ := b.complete
  exact Option.some.inj ((one (n+m) (Nat.le_add_right _ _)).symm.trans
    (two (n+m) (Nat.le_add_left _ _)))

theorem before_next (req : Request) (ops : Methods S) (h : Heap S)
    (now : f.stage = .pull it cb) (full : maxIndex ≤ count f.rows) :
    Step req ops h f h (f.move (.close it .overflow .typeError)) := by
  rw [Step,now]
  dsimp only
  rw [ite_eq_left full]
  exact ⟨rfl,rfl⟩

theorem nextFailure {e : Value} (req : Request) (now : f.stage = .pull it cb)
    (ok : count f.rows < maxIndex) (did : ops.next it h = some (.throwValue e,t)) :
    Runs req ops h f ⟨.next,.throwValue e,t,f.rows,f.valid⟩ := by
  refine .more (t := t) (g := f.move (.stop .next (.throwValue e))) ?_ (.done rfl)
  rw [Step,now]
  dsimp only
  rw [ite_eq_right (Nat.not_le.mpr ok)]
  exact ⟨_,did,rfl⟩

theorem callbackFailure {e : Value} (req : Request) (now : f.stage = .visit it cb v)
    (did : ops.effects.call cb .undef [v,.primitive (.number (.ofNat (count f.rows)))] h =
      (.throwValue e,t)) :
    Step req ops h f t (f.move (.close it .callback (.thrown e))) := by
  rw [Step,now]
  exact ⟨_,did,rfl⟩

theorem keyFailure {e : Value} {f : Frame .property} (req : Request)
    (now : f.stage = .convert it cb v k) (did : ops.toPropertyKey k h = some (.throwValue e,t)) :
    Step req ops h f t (f.move (.close it .key (.thrown e))) := by
  rw [Step,now]
  exact ⟨_,did,rfl⟩

theorem noCoercion {f : Frame .collection} (req : Request) (ops : Methods S) (h : Heap S)
    (now : f.stage = .convert it cb v k) :
    Step req ops h f h (f.group it cb v (canonical k) (collection k)) := by
  rw [Step,now]
  exact ⟨rfl,rfl⟩

theorem index (f : Frame mode) (it cb : ObjectId) (v k : Value) (ok : Allowed mode k) :
    count (f.group it cb v k ok).rows = count f.rows + 1 := count_add _ _ _

theorem closePreserves {got : Outcome S Value} {origin : Origin} {why : Reason}
    (now : f.stage = .close it origin why)
    (did : Get ops.effects.call h it returnKey (.object it) h.nodes.length got) :
    Runs req ops h f ⟨origin,pending why,(invoke ops.effects it got).2,f.rows,f.valid⟩ := by
  refine .more (t := (invoke ops.effects it got).2)
    (g := f.move (.stop origin (pending why))) ?_ (.done rfl)
  rw [Step,now]
  refine ⟨_,⟨_,did,?_⟩,rfl⟩
  cases why <;> rfl

end Groups

end JsProof.Objects.Keyed
