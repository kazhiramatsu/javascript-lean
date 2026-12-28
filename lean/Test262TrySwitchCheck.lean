import Test262TrySwitchGuard

/-!
An ordinary call must return its exact expected integer before the error-message operand is skipped. The wrapped form also executes a containing try statement, including catch on an escaping failure. Every observed clean suffix forces a clean prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TrySwitch
open TryLoop (Stmt Store compile monitored)
open GeneratorMeta (unpack repack)

def outer (n : Int) : TryFunction.Caller where
  parameter := some .e
  expectsThrow := false
  inside := .branch (.global returned) .strictUnequal (.integer n)
    (.simple (.message (.global returned)))
  handler := .simple .fail
  after := .simple .empty

inductive Instruction where
  | plain (p : Stmt)
  | expect (f : Function) (v n : Int)
  | wrapped (f : Function) (v n : Int)
  deriving Lean.ToExpr

def Instruction.step : Instruction → Store → Option Store
  | .plain p,s => do
    let (.normal _,t) ← compile p [] s | none
    pure t
  | .expect f v n,s => do
    let (.ok a,t) ← f.invoke v s | none
    guard (decide (a = .integer n))
    pure t
  | .wrapped f v n,s => do
    let (a,t) ← f.invoke v (TryFunction.enter s)
    let (.normal _,u) ← (outer n).observe 3 a [] t | none
    pure u

inductive Step : Instruction → Store → Store → Prop where
  | plain : compile p [] s = some (.normal x,t) → Step (.plain p) s t
  | expect : Called f v s (.ok (.integer n)) t → Step (.expect f v n) s t
  | wrapped : Called f v (TryFunction.enter s) a t →
      (outer n).observe 3 a [] t = some (.normal x,u) → Step (.wrapped f v n) s u

theorem step_iff {i : Instruction} {s t} : i.step s = some t ↔ Step i s t := by
  constructor
  · intro ok
    cases i with
    | plain p =>
      obtain ⟨⟨r,w⟩,hit,eq⟩ := unpack ok
      cases r <;> cases eq
      exact .plain hit
    | expect f v n =>
      obtain ⟨⟨r,w⟩,hit,eq⟩ := unpack ok
      cases r with
      | error => cases eq
      | ok a =>
        obtain ⟨_,h,endEq⟩ := unpack eq
        have same : a = .integer n := of_decide_eq_true (GeneratorMeta.guarded h)
        cases same
        cases endEq
        exact .expect (invoke_iff.mp hit)
    | wrapped f v n =>
      obtain ⟨⟨a,w⟩,hit,ok⟩ := unpack ok
      obtain ⟨⟨r,u⟩,outside,eq⟩ := unpack ok
      cases r <;> cases eq
      exact .wrapped (invoke_iff.mp hit) outside
  · intro ok
    cases ok with
    | plain hit => exact repack hit rfl
    | expect hit =>
      refine repack (invoke_iff.mpr hit) (repack (x := ()) ?_ rfl)
      unfold guard
      rw [ite_eq_left (decide_eq_true rfl)]
      rfl
    | wrapped hit outside => exact repack (invoke_iff.mpr hit) (repack outside rfl)

theorem Step.safe {i s t} (hit : Step i s t) : s.failed ≤ t.failed := by
  cases hit with
  | plain ran => exact monitored _ _ _ _ ran
  | expect ran => exact ran.safe
  | wrapped ran outside =>
    have guardSafe := TryFunction.caller_safe _ _ _ _ _ _ outside
    exact Nat.le_trans ran.safe guardSafe

abbrev Program := List Instruction

def run : Program → Store → Option Store
  | [],s => some s
  | i::p,s => do run p (← i.step s)

inductive Trace : Program → Store → Store → Prop where
  | done : Trace [] s s
  | step : Step i s t → Trace p t u → Trace (i::p) s u

theorem run_iff {p s u} : run p s = some u ↔ Trace p s u := by
  constructor
  · induction p generalizing s with
    | nil => intro ok;cases ok;exact .done
    | cons i p ih =>
      intro ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .step (step_iff.mp first) (ih rest)
  · intro ok
    induction ok with
    | done => rfl
    | step h _ ih => exact repack (step_iff.mpr h) ih

theorem Trace.safe {p s t} (hit : Trace p s t) : s.failed ≤ t.failed := by
  induction hit with
  | done => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans h.safe ih

theorem split_safe {p q s t u} (a : Trace p s t) (b : Trace q t u)
    (clean : u.failed = 0) : s.failed = 0 ∧ t.failed = 0 := by
  have bounds := b.safe
  rw [clean] at bounds
  exact ⟨Nat.eq_zero_of_le_zero (Nat.le_trans a.safe bounds),Nat.eq_zero_of_le_zero bounds⟩

def check (p : Program) :=
  match run p {} with
  | some u => decide (0 < u.finalized) && decide (u.failed = 0)
  | none => false

def Observed (p : Program) : Prop :=
  ∃ u, Trace p {} u ∧ 0 < u.finalized ∧ u.failed = 0

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro h
    unfold check at h
    cases hit : run p {} with
    | none => rw [hit] at h;cases h
    | some u =>
      rw [hit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      exact ⟨u,run_iff.mp hit,h⟩
  · rintro ⟨u,hit,clean⟩
    rw [check,run_iff.mpr hit]
    exact (show (decide (0 < u.finalized) && decide (u.failed = 0)) = true from by
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact clean)

end JsProof.Test262.TrySwitch
