import FlowCounterBounds
import ObjectCountedLoopRun

/-!
Project a finite interval of static tests, independent of Script execution,
into a VM trace. Each step may itself be a compound plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Counter
open Objects
open TopLevel (Env)
open Objects.CountedLoop (value Increment)
variable {S W A B : Type} {s t u : S} {a : A} {b : B}
  {e f d : Env} {strict : Bool} {k : Key} {i n m limit : Nat}

variable {test : Nat → Bool} {step : Nat → Code S Unit}

def checks (step : Nat → Code S Unit) (i n : Nat) : Code S Unit :=
  Series.compile step (List.range' i n)

theorem checks_iff
    (one : ∀ {i s t}, Trace (step i) s () t ↔ test i = true ∧ s = t) :
    Trace (checks step i n) s () t ↔ CountedLoop.checks test i n = true ∧ s = t := by
  induction n generalizing s i with
  | zero =>
    rw [checks,List.range'_zero,trace_iff,Series.empty,CountedLoop.checks,and_iff_right rfl]
  | succ n ih =>
    rw [checks,List.range'_succ,trace_iff,Series.cons,CountedLoop.checks,Bool.and_eq_true]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨ok,rfl⟩ := one.mp (trace_iff.mpr first)
      obtain ⟨rest,eq⟩ := ih.mp (trace_iff.mpr tail)
      exact ⟨⟨ok,rest⟩,eq⟩
    · rintro ⟨⟨ok,rest⟩,eq⟩
      exact ⟨_,trace_iff.mp (one.mpr ⟨ok,rfl⟩),trace_iff.mp (ih.mpr ⟨rest,eq⟩)⟩

theorem interval
    (one : ∀ {i s t}, Trace (step i) s () t ↔ test i = true ∧ s = t)
    (le : i ≤ limit) :
    Trace (checks step i (limit-i)) s () s ↔ ∀ y, i ≤ y → y < limit → test y = true := by
  rw [checks_iff one,and_iff_left rfl,CountedLoop.checks_iff,Nat.add_sub_of_le le]

end JsProof.Flow.Counter
