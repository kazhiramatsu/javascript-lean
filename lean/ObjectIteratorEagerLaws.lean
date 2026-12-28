import ObjectIteratorEager

/-!
Fuel-independent execution, exact iteration count, callback arguments and
three distinct outcomes of termination. An abrupt callback triggers close
with its original error. Failing in IteratorStepValue or reaching the end
of the iterator does not invoke return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Eager
open Assignment.Closing (Hooks Closed close close_iff)

variable {S : Type}

inductive Transition (ops : Hooks S) (r : Record) (h : Heap S) (c : Cursor) : Transfer S → Prop where
  | failed (obtained : Moved ops true r h (.failed stage cause,t)) :
      Transition ops r h c (.stop (failure cause),t)
  | done (obtained : Moved ops true r h (.exhausted,t)) :
      Transition ops r h c (.stop (exhausted c.op),t)
  | item (obtained : Moved ops true r h (.item v,t))
      (used : accept ops r c t v = some out) : Transition ops r h c out

inductive Reaches (ops : Hooks S) (r : Record) :
    Heap S → Cursor → Nat → Outcome S Result → Prop where
  | done (last : Transition ops r h c (.stop exit,t)) : Reaches ops r h c 1 (exit,t)
  | more (first : Transition ops r h c (.more next,t)) (rest : Reaches ops r t next n result) :
      Reaches ops r h c (n+1) result

variable {ops : Hooks S} {r : Record} {h t : Heap S} {c : Cursor}
  {out : Transfer S} {z : Outcome S Result} {budget n : Nat}

theorem tick_iff : tick ops r h c = some out ↔ Transition ops r h c out := by
  constructor
  · intro ok
    obtain ⟨⟨status,t⟩,got,used⟩ := Assign.bind_some_iff.mp ok
    cases status with
    | failed => cases used; exact .failed (step_iff.mp got)
    | exhausted => cases used; exact .done (step_iff.mp got)
    | item => exact .item (step_iff.mp got) used
  · intro valid
    cases valid with
    | failed got | done got => rw [tick,got.run];rfl
    | item got used => rw [tick,got.run];exact used

theorem Reaches.run (ok : Reaches ops r h c n z) (enough : n ≤ budget) :
    drive ops r h c budget = some z := by
  induction ok generalizing budget with
  | done last =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr last];rfl
  | more first _ ih =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr first];exact ih (Nat.le_of_succ_le_succ enough)

theorem drive_iff :
    drive ops r h c budget = some z ↔ ∃ k, k ≤ budget ∧ Reaches ops r h c k z := by
  constructor
  · intro ok
    induction budget generalizing h c with
    | zero => cases ok
    | succ n ih =>
      obtain ⟨⟨event,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
      cases event with
      | more next =>
        obtain ⟨k,le,reached⟩ := ih rest
        exact ⟨k+1,Nat.succ_le_succ le,.more (tick_iff.mp got) reached⟩
      | stop exit =>
        cases rest
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.done (tick_iff.mp got)⟩
  · rintro ⟨_,enough,reached⟩
    exact reached.run enough

theorem drive_monotone {more} (ok : drive ops r h c budget = some z) (le : budget ≤ more) :
    drive ops r h c more = some z := by
  obtain ⟨_,first,reached⟩ := drive_iff.mp ok
  exact reached.run (Nat.le_trans first le)

theorem Reaches.unique {n' z'} (one : Reaches ops r h c n z) (two : Reaches ops r h c n' z') :
    z = z' :=
  Option.some.inj ((one.run (Nat.le_max_left n n')).symm.trans (two.run (Nat.le_max_right n n')))

theorem Reaches.count {n' z'} (one : Reaches ops r h c n z) (two : Reaches ops r h c n' z') :
    n = n' := by
  induction one generalizing n' z' with
  | done last =>
    cases two with
    | done => rfl
    | more other =>
      cases Option.some.inj ((tick_iff.mpr last).symm.trans (tick_iff.mpr other))
  | more first _ ih =>
    cases two with
    | done other =>
      cases Option.some.inj ((tick_iff.mpr first).symm.trans (tick_iff.mpr other))
    | more other rest =>
      cases Option.some.inj ((tick_iff.mpr first).symm.trans (tick_iff.mpr other))
      exact congrArg Nat.succ (ih rest)

theorem callback_failure {fn args e read}
    (bad : ops.call fn .undef args h = (.throwValue e,t))
    (returned : Get ops.call t r.iterator Assignment.Closing.returnKey
      (.object r.iterator) t.nodes.length read) (v : Value) :
    callback ops r c v h fn args = some (.stop (.throwValue e),
      (Assignment.Closing.invoke ops r.iterator read).2) := by
  rw [callback,bad]
  change unwind ops r t (.throwValue e) = _
  rw [unwind,Assignment.Closing.keep_original returned e]
  rfl

theorem empty_unseeded {fn} (got : Moved ops true r h (.exhausted,t)) :
    Reaches ops r h ⟨.reduce fn none,0⟩ 1 (.typeError,t) := .done (.done got)

theorem first_unseeded {fn v} (got : Moved ops true r h (.item v,t)) :
    Transition ops r h ⟨.reduce fn none,0⟩ (.more ⟨.reduce fn (some v),1⟩,t) :=
  .item got rfl

theorem first_seeded {fn v a} (got : Moved ops true r h (.item v,t))
    (cb : callback ops r ⟨.reduce fn (some a),0⟩ v t fn [a,v,index 0] = some out) :
    Transition ops r h ⟨.reduce fn (some a),0⟩ out :=
  .item got cb

theorem find_and_close {fn v w i final}
    (got : Moved ops true r h (.item v,t))
    (cb : ops.call fn .undef [v,index i] t = (.normal w,final))
    (matchFound : Properties.truthy w = true)
    (closed : Closed ops final r.iterator (.normal (.value v)) z) :
    Reaches ops r h ⟨.find fn,i⟩ 1 z := by
  obtain ⟨exit,f⟩ := z
  refine .done (.item got ?_)
  change callback _ _ _ _ _ _ _ = _
  rw [callback,cb]
  change (if Properties.truthy w then unwind ops r final (.normal (.value v)) else _) = _
  rw [ite_eq_left matchFound,unwind,close_iff.mpr closed]
  rfl

end Eager

end JsProof.Objects.Iteration
