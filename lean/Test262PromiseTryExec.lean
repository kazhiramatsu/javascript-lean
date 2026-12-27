import Test262PromiseTryReport

/-!
The executable verdict is equivalent to a non-vacuous synchronous run and all checked source assertions. The invalid-receiver list is traversed in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseTry
open AsyncPromiseTry (Family)

def File.run : File → Option (Bool × State)
  | .invalid tests => if tests.isEmpty then none else some (probes {} tests)
  | .direct p => do
    let b ← build {} .base
    return verify b.state (inspect b.actual.family p)
  | .counted p c => do
    guard (decide (c.count ≤ 2^53))
    let b ← build {} .sub
    return verify b.state (inspect b.actual.family p ++ counter b.state c)

inductive File.Execution : File → State → Prop where
  | invalid {tests : List Probe} {last} : tests.isEmpty = false → Checked {} tests last →
      Execution (.invalid tests) last
  | direct {p b last} : Constructed {} .base b →
      Recorded b.state (inspect b.actual.family p) last → Execution (.direct p) last
  | counted {p c b last} : c.count ≤ 2^53 → Constructed {} .sub b →
      Recorded b.state (inspect b.actual.family p ++ counter b.state c) last →
      Execution (.counted p c) last

theorem File.run_iff (f : File) (last : State) :
    f.run = some (true,last) ↔ f.Execution last := by
  constructor
  · intro h
    cases f with
    | invalid ps =>
      rw [run] at h
      cases shape : ps.isEmpty with
      | true => rw [shape] at h; cases h
      | false =>
        rw [shape] at h
        exact .invalid shape ((probes_iff _ _ _).mp (Option.some.inj h))
    | direct p =>
      rw [run] at h
      obtain ⟨b,built,h⟩ := Async.bind_some h
      exact .direct (build_iff.mp built) ((verify_iff _ _ _).mp (Option.some.inj h))
    | counted p c =>
      rw [run] at h
      obtain ⟨small,h⟩ := AsyncPromiseIter.guardSome h
      obtain ⟨b,built,h⟩ := Async.bind_some h
      exact .counted (of_decide_eq_true small) (build_iff.mp built)
        ((verify_iff _ _ _).mp (Option.some.inj h))
  · intro h
    cases h with
    | invalid count done =>
      rw [run,count]
      exact congrArg some ((probes_iff _ _ _).mpr done)
    | direct built checks =>
      rw [run,build_iff.mpr built]
      exact congrArg some ((verify_iff _ _ _).mpr checks)
    | counted valid built checks =>
      rw [run,build_iff.mpr built]
      rw [guard]
      rw [ite_eq_left (decide_eq_true valid)]
      exact congrArg some ((verify_iff _ _ _).mpr checks)

def File.Success (f : File) (last : State) : Prop :=
  f.Execution last ∧ last.Normal

def File.check (f : File) : Bool :=
  f.run.any fun result => result.1 && result.2.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ last, f.Success last := by
  unfold check
  constructor
  · intro ok
    cases e : f.run with
    | none => rw [e] at ok; cases ok
    | some result =>
      obtain ⟨b,s⟩ := result
      rw [e] at ok
      obtain ⟨pass,normal⟩ := Bool.and_eq_true_iff.mp ok
      change b = true at pass
      subst b
      exact ⟨s,(f.run_iff _).mp e,(s.normal_iff).mp normal⟩
  · rintro ⟨last,run,ok⟩
    rw [(f.run_iff _).mpr run]
    exact last.normal_iff.mpr ok

theorem File.Execution.unique {f : File} {s t : State}
    (left : f.Execution s) (right : f.Execution t) : s = t := by
  have h := Option.some.inj (((f.run_iff _).mpr left).symm.trans ((f.run_iff _).mpr right))
  exact (Prod.mk.inj h).2

end JsProof.Test262.PromiseTry
