import Test262DateClockPairRun

/-! These clocks differ only in their second reading. In a single UTC
environment, advancing a second exercises the inclusive bound, and a
two-second pause makes the first assertion fail. This is a diagnostic
about actual elapsed time, separate from a time zone precondition. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateClockPair
open Objects Objects.Dates
open Temporal.Options (ascii)

def hostUTC : English.Host := ⟨fun _ => none,English.nativeReader⟩

theorem lawUTC : English.Agrees hostUTC := English.admits _

def origin : Sample hostUTC :=
  ⟨⟨0,by change -limit ≤ 0 ∧ 0 ≤ limit;decide⟩,
    ascii "Thu Jan 01 1970 00:00:00 GMT+0000",by decide +kernel,rfl⟩

def tick : Sample hostUTC :=
  ⟨⟨1000,by change -limit ≤ 1000 ∧ 1000 ≤ limit;decide⟩,
    ascii "Thu Jan 01 1970 00:00:01 GMT+0000",by decide +kernel,rfl⟩

def pause : Sample hostUTC :=
  ⟨⟨2000,by change -limit ≤ 2000 ∧ 2000 ≤ limit;decide⟩,
    ascii "Thu Jan 01 1970 00:00:02 GMT+0000",by decide +kernel,rfl⟩

def advances : Frame hostUTC := ⟨origin,tick⟩
def delayed : Frame hostUTC := ⟨origin,pause⟩

theorem edge : Timely advances ∧ origin.text ≠ tick.text :=
  ⟨within (by decide) (by decide),by decide⟩

def monotone : Nat → Frame hostUTC
  | 0 => advances
  | _+1 => ⟨tick,tick⟩

theorem timely (n : Nat) : Timely (monotone n) := by
  cases n with
  | zero => exact edge.1
  | succ => exact .inl rfl

theorem negativeBoundary :
    stamp ⟨-1,by change -limit ≤ -1 ∧ -1 ≤ limit;decide⟩ = -1000 := rfl

theorem missed : ¬Timely delayed := by
  intro bound
  have bad : accepts (-2000) = some false := rfl
  have impossible : false = true := Option.some.inj (bad.symm.trans (window bound).1)
  cases impossible

theorem late (state : State w) : Compared w delayed false :=
  .difference (by decide) (IntrinsicOwn.HasSlot.read state.abs) rfl
    (parsed lawUTC state _) (parsed lawUTC state _) (arithmetic lawUTC _ _ rfl rfl)

def stopped (p : Program) : Prop :=
  ∃ row rest t, p = row::rest ∧ row.affirmative = true ∧ Observed start delayed row t false

theorem all_assertions {p} (ok : check p = true) : p.all Row.affirmative = true := by
  rw [check,Bool.and_eq_true] at ok
  exact ok.2

theorem counterexample {p} (ok : check p = true) :
    stopped p ∧ ¬ Runs (fun _ => delayed) 0 start p := by
  cases p with
  | nil => cases ok
  | cons row rest =>
    have all : (row::rest).all Row.affirmative = true := (all_assertions ok)
    rw [List.all_cons,Bool.and_eq_true] at all
    have yes := all.1
    obtain ⟨t,post,step⟩ := observed (f := delayed) initial row
    refine ⟨⟨row,rest,t,rfl,yes,step _ (late post)⟩,?_⟩
    intro alleged
    cases alleged with
    | step seen _ =>
      cases seen with
      | complete _ _ _ _ _ _ result =>
        have impossible : false = true := (deterministic (late post) result).trans yes
        cases impossible

def Verified (p : Program) :=
  (∀ host, English.Agrees host → ∀ clock : Nat → Frame host,
    (∀ n, Timely (clock n)) → Runs clock 0 start p) ∧
  Runs monotone 0 start p ∧ stopped p ∧ ¬ Runs (fun _ => delayed) 0 start p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨fun _ law clock bound => run law clock bound initial _ (all_assertions ok),
    run lawUTC monotone timely initial _ (all_assertions ok),counterexample ok⟩

end JsProof.Test262.DateClockPair
