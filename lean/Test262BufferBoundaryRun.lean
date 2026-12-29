import Test262BufferBoundaryResize

/-!
The resize case verifies both allocation outcomes. The unbound case instead catches
a ReferenceError before argument evaluation. No call to grow is attributed to it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferBoundary
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Attempt


inductive Pair where
  | resize (failure success : Result)
  | skipped (r : Growth)
  deriving Repr, DecidableEq, Lean.ToExpr

def resizeGate (b : Init) (n : Option Nat) (e : Nat) :=
  b.ready && BufferAttempt.available .resize && admitted b n &&
    decide (len n ≤ b.max ∧ e = len n)

def skipGate (b : Init) :=
  b.ready && BufferAttempt.available .grow && Realm.available "ab"

def run (strict : Bool) : Program → Option Pair
  | .resize b n e =>
    if resizeGate b n e then do
      let a ← step b n e false
      let c ← step b n e true
      return .resize a c
    else none
  | .unbound b n =>
    if skipGate b then (evaluate strict "ab" b.length b.max n).map Pair.skipped else none

inductive Runs (strict : Bool) : Program → Pair → Prop
  | resize : resizeGate b n e = true → Step b n e false a → Step b n e true c →
      Runs strict (.resize b n e) (.resize a c)
  | skipped : skipGate b = true →
      getValue strict "ab" = some (.throwValue (exception environment).1,(exception environment).2) →
      getValue strict "result" = some (.normal (.object 0 false,.undef),environment) →
      evaluate strict "ab" b.length b.max n = some ⟨.missing,0,b.length⟩ →
      Runs strict (.unbound b n) (.skipped ⟨.missing,0,b.length⟩)

theorem Runs.finished (ok : Runs strict p answer) : run strict p = some answer := by
  cases ok with
  | resize gate a c =>
    rw [run,ite_eq_left gate,step_iff.mpr a]
    change (step _ _ _ true).bind (fun x => some (Pair.resize _ x)) = _
    rw [step_iff.mpr c]; rfl
  | skipped gate _ _ caught =>
    rw [run,ite_eq_left gate,caught]; rfl

theorem run_iff {strict p r} : run strict p = some r ↔ Runs strict p r := by
  refine ⟨?_,Runs.finished⟩
  cases p with
  | resize b n e =>
    rw [run]
    split
    next gate =>
      cases a : step b n e false with
      | none => intro h; cases h
      | some first =>
        cases c : step b n e true with
        | none => intro h; cases h
        | some second => intro h; cases h; exact .resize gate (step_iff.mp a) (step_iff.mp c)
    · intro h; cases h
  | unbound b n =>
    rw [run]
    split
    next gate =>
      rw [no_invocation]
      intro h; cases h
      exact .skipped gate (missing strict).2.2.2.1 (declared strict).2.2
        (no_invocation strict b.length b.max n)
    · intro h; cases h

def Pair.pick : Pair → Bool → Option Result
  | .resize a b,r => some (if r then b else a)
  | .skipped _,_ => none

theorem Runs.every {strict b n e pair} (ok : Runs strict (.resize b n e) pair)
    (resources : Bool) :
    ∃ r, pair.pick resources = some r ∧ Step b n e resources r ∧
      r.caught = !resources ∧ r.value = .undef ∧
      r.lengthRead = (if resources then some (len n) else none) := by
  cases ok with
  | resize gate failure success =>
    have within : len n ≤ b.max := (of_decide_eq_true ((Bool.and_eq_true _ _).mp gate).2).1
    cases resources
    · refine ⟨_,rfl,failure,?_,failure.summary.1,?_⟩
      all_goals
        cases failure with
        | caught _ => rfl
        | normal done _ => cases done
    · refine ⟨_,rfl,success,?_,success.summary.1,?_⟩
      all_goals
        cases success with
        | caught done =>
          rcases done.refused.2 with excessive | no
          · exact False.elim (Nat.not_lt_of_ge within excessive)
          · cases no
        | normal done _ => cases done; rfl

theorem Runs.did_not_call {strict b n pair} (ok : Runs strict (.unbound b n) pair) :
    pair = .skipped ⟨.missing,0,b.length⟩ ∧
    ∀ r, evaluate strict "sab" b.length b.max n = some r → r.calls = 1 := by
  cases ok
  exact ⟨rfl,fun _ called => called_once called⟩

theorem Runs.uniform {strict p pair} (ok : Runs strict p pair) (mode : Bool) :
    Runs mode p pair := by
  cases ok with
  | resize g a c => exact .resize g a c
  | skipped gate _ _ _ =>
    exact .skipped gate (missing mode).2.2.2.1 (declared mode).2.2 (no_invocation mode _ _ _)

end JsProof.Test262.BufferBoundary
