import Test262WhileLabelOuter

/-!
The counter check uses the generic termination proof, including the exact distance and binary64 representability of every reached increment. Nested checks compose an all-state inner summary with an outer trace and the original short-circuit guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLabel
open WhileLoop (Order Code Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open ClassicForLabel (discharge)
open JsProof.Values (Number)
open ClassicForUpdate (Exact)

def compare (i j : Nat) := Harness.same (.number (.ofNat i)) (.number (.ofNat j))

def checkCount (i cut expected : Nat) :=
  decide (i < cut) && decide (cut ≤ 2^53) && compare cut expected

structure Counted (o : Order) (i cut expected : Nat) : Prop where
  span : ∃ n, i+1+n = cut ∧ Execution o (counter cut) [] (tests o n) i (destination cut)
  fit : cut ≤ 2^53
  exactSteps : ∀ k, k < cut → Exact k ∧ Exact (k+1) ∧ Exact cut ∧
    (k+1 = cut ↔ Number.ofNat (k+1) = Number.ofNat cut)
  exits : labelExit (destination cut).exit = .normal (some .undef)
  checked : compare (destination cut).state expected = true

theorem count_iff : checkCount i cut expected = true ↔ Counted o i cut expected := by
  rw [checkCount,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pos,fit⟩,same⟩
    have span := Nat.add_sub_of_le (show i+1 ≤ cut from pos)
    exact ⟨⟨_,span,counted o span⟩,fit,fun _ lt => precise lt fit,(skipped _).2,same⟩
  · rintro ⟨⟨n,span,_⟩,fit,_,_,same⟩
    exact ⟨⟨Nat.le_trans (Nat.le_add_right (i+1) n) (Nat.le_of_eq span),fit⟩,same⟩

def guardTest (p : Nest) (s : Store) :=
  s.a.test && s.b.test && !s.c.test && (if p.negateLast then !s.d.test else s.d.test)

def guarded (p : Nest) (s : Store) : Prop :=
  ((s.a.test = true ∧ s.b.test = true) ∧ s.c.test = false) ∧
    (if p.negateLast then !s.d.test else s.d.test) = true

theorem guard_iff : guardTest p s = true ↔ guarded p s := by
  rw [guardTest,guarded,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true']

def done (r : Final Store) :=
  decide (discharge (some "do_out") r.exit = .normal (some .undef))

def checkNest (p : Nest) :=
  match WhileLoop.run p.order p.code ["do_out"] 2 {} with
  | some r => done r && guardTest p r.state
  | none => false

structure Nested (p : Nest) : Prop where
  inside : ∀ s, Execution p.order p.inside.code ["do_in"] (tests p.order 0)
    s (p.inside.out p.order s)
  outside : ∃ n r, n ≤ 2 ∧ Execution p.order p.code ["do_out"] n {} r ∧
    discharge (some "do_out") r.exit = .normal (some .undef) ∧ guarded p r.state

theorem nest_iff : checkNest p = true ↔ Nested p := by
  constructor
  · intro h
    unfold checkNest at h
    cases eq : WhileLoop.run p.order p.code ["do_out"] 2 {} with
    | none => rw [eq] at h;cases h
    | some r =>
      rw [eq,Bool.and_eq_true,done,decide_eq_true_eq,guard_iff] at h
      obtain ⟨n,le,ran⟩ := WhileLoop.run_iff.mp eq
      exact ⟨p.inside.steps _,n,r,le,ran,h⟩
  · rintro ⟨_,_,r,le,ran,h⟩
    rw [checkNest,(ran.exact 2).1.mpr le]
    change (done r && guardTest p r.state) = true
    rw [Bool.and_eq_true,done,decide_eq_true_eq,guard_iff]
    exact h

inductive Program where
  | nested (p : Nest)
  | block (o : Order) (start cut expected : Nat)
  deriving Lean.ToExpr

def check : Program → Bool
  | .nested p => checkNest p
  | .block _ start cut expected => checkCount start cut expected

def Observed : Program → Prop
  | .nested p => Nested p
  | .block o start cut expected => Counted o start cut expected

theorem check_iff : check p = true ↔ Observed p := by
  cases p with
  | nested => exact nest_iff
  | block => exact count_iff

end JsProof.Test262.WhileLabel
