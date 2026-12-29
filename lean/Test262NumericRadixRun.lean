import Test262NumericRadixPlan

/-!
Every program includes a radix 3 call. Exact readings establish the corresponding SameValue and completion. Rejecting discretionary approximations never certifies the program unconditionally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
open JsProof.Values JsProof.Values.Binary64
open NumericPrefix (Policy prescribed literal select digits Reads choose Call)
open NumericSpaces (checks Steps sequence entry)

def approved (a : Program) : Bool :=
  a.ready && checks a.accept 2 (a.stop-2)

def Good (a : Program) : Prop :=
  a.ready = true ∧ Steps a.Row a.stop 2

theorem limits (a : Program) : 3 < a.stop ∧ a.stop ≤ 37 := by
  cases a <;> rw [Program.stop] <;> decide

theorem approved_iff : approved a = true ↔ Good a := by
  have h := limits a
  have eq : 2+(a.stop-2) = a.stop :=
    Nat.add_sub_of_le (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_of_lt h.1))
  have bound : 2+(a.stop-2) ≤ 2^53 := by
    rw [eq]
    exact Nat.le_trans h.2 (by decide)
  rw [approved,Good,Bool.and_eq_true,sequence _ _ _ _ bound (Program.row_iff a),eq]

def Assumes (a : Program) (p : Policy) :=
  ∀ i, 2 ≤ i → i < a.stop → ∀ e, a.event i = some e → e.Exact p

theorem exact_choice (a : Program) : Assumes a literal :=
  fun _ _ _ e _ => e.literal_exact

def Invocation (a : Program) (p : Policy) (i : Nat) :=
  ∃ e, a.event i = some e ∧ e.call.Effect p (signed e.neg e.n)

structure Exit where
  result : Datum
  counter : Option Nat
  deriving Repr,DecidableEq,Lean.ToExpr

def Executes (a : Program) (p : Policy) (out : Exit) :=
  a.ready = true ∧ Steps (Invocation a p) a.stop 2 ∧ out = ⟨.undef,a.counter⟩

theorem effects (ok : Good a) (assumeExact : Assumes a p) :
    Executes a p out ↔ out = ⟨.undef,a.counter⟩ := by
  refine ⟨fun run => run.2.2,fun eq => ⟨ok.1,?_,eq⟩⟩
  have atStart := ok.2.bounds.1
  have same : 2 + (a.stop - 2) = a.stop := Nat.add_sub_of_le atStart
  have all : ∀ j, 2 ≤ j → j < a.stop → Invocation a p j := by
    intro j lo hi
    obtain ⟨e,hit,good⟩ := ok.2.bounds.2 j lo hi
    exact ⟨e,hit,Event.invocation good (assumeExact j lo hi e hit)⟩
  have bound : a.stop ≤ 2^53 := Nat.le_trans (limits a).2 (by decide)
  have result := Steps.complete (Invocation a p) 2 (a.stop-2)
    (same.symm ▸ bound) (by rw [same]; exact all)
  rw [same] at result
  exact result

theorem Program.event_r (ok : Program.event a i = some e) : e.r = i := by
  cases a with
  | constant => cases ok; rfl
  | terminated xs s =>
    rw [event] at ok
    cases h : entry xs (i-2) <;> rw [h] at ok <;> cases ok
    rfl
  | neighbor =>
    obtain ⟨_,_,rfl⟩ := neighboring ok
    rfl
  | statements =>
    obtain ⟨_,rfl⟩ := from_statement ok
    rfl

theorem discretionary (ok : Good a) :
    ∃ e, a.event 3 = some e ∧ e.r = 3 ∧ e.call.eval NumericPrefix.reject = none ∧
      e.call.eval literal = some (signed e.neg e.n) := by
  obtain ⟨e,hit,good⟩ := ok.2.bounds.2 3 (by decide) (limits a).1
  have r := Program.event_r hit
  have no : ¬ prescribed e.r e.n := by
    rw [r]
    intro h
    rcases h with h|h|h|h|h|⟨h,_⟩ <;> cases h
  exact ⟨e,hit,r,Event.not_prescribed good no,Event.observed good e.literal_exact⟩

theorem refuses_reject (ok : Good a) : ¬ Executes a NumericPrefix.reject out := by
  intro run
  obtain ⟨e,hit,_,no,_⟩ := discretionary ok
  obtain ⟨f,other,x⟩ := run.2.1.bounds.2 3 (by decide) (limits a).1
  cases Option.some.inj (hit.symm.trans other)
  cases no.symm.trans (Call.eval_iff.mpr x)

end JsProof.Test262.NumericRadix
