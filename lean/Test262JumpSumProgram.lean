import Test262JumpSumTrace

/-!
The predicted terminal index equals the exact number of test steps. A SameValue comparison with the projected sum is valid precisely for the actual finite loop execution. No proposed answer is taken from a metadata field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpSum
open GeneratorMeta (V)
open Values (Number)

structure Program where
  limit : Nat
  mode : Mode
  expected : Nat
  message : Values.Text
  deriving Lean.ToExpr

def output (p : Program) := match p.mode with
  | .stopAfter m => sums m
  | .skipAll => skipped p.limit

def terms (p : Program) := match p.mode with
  | .stopAfter m => m+1
  | .skipAll => 0

def Safe (p : Program) : Prop :=
  p.limit+1 ≤ 2^53 ∧ terms p ≤ p.limit ∧ (output p).sum ≤ 2^53 ∧ p.expected ≤ 2^53

def certificate (p : Program) :=
  TryLoop.Trace (machine p.limit p.mode) (output p).i true .undef
    ⟨1,0⟩ (.normal (some .undef),output p)

theorem full {p} (ok : Safe p) : certificate p := by
  obtain ⟨small,inRange,fit,_⟩ := ok
  obtain ⟨limit,mode,want,msg⟩ := p
  cases mode with
  | skipAll => exact continued small limit 0 (Nat.zero_add limit)
  | stopAfter m =>
    exact prior (m := m) inRange (Nat.le_trans (Nat.le_succ _) small) fit m 0 (Nat.zero_add m) .undef

def compare (p : Program) (s : State) :=
  Harness.same (.number (.ofNat s.sum)) (.number (.ofNat p.expected))

def check (p : Program) : Bool :=
  decide (p.limit+1 ≤ 2^53) && (decide (terms p ≤ p.limit) &&
    (decide ((output p).sum ≤ 2^53) && (decide (p.expected ≤ 2^53) &&
      decide ((output p).sum = p.expected))))

def Observed (p : Program) : Prop :=
  Safe p ∧ certificate p ∧ compare p (output p) = true ∧
    ∀ fuel, (machine p.limit p.mode).run fuel true .undef ⟨1,0⟩ =
      if (output p).i ≤ fuel then some (.normal (some .undef),output p) else none

theorem agrees {p : Program} (ok : Safe p) :
    compare p (output p) = true ↔ (output p).sum = p.expected := by
  rw [compare,Harness.same_iff]
  exact ⟨fun h => Number.natural_injective ok.2.2.1 ok.2.2.2 (Values.Datum.number.inj h),
    fun h => by rw [h]⟩

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,eq⟩
    have ok : Safe p := ⟨a,b,c,d⟩
    exact ⟨ok,full ok,(agrees ok).mpr eq,TryLoop.Trace.exact (full ok)⟩
  · rintro ⟨ok,_,checked,_⟩
    exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,(agrees ok).mp checked⟩

theorem wrong_sum {p : Program} (ok : Safe p) (bad : (output p).sum ≠ p.expected) :
    certificate p ∧ compare p (output p) ≠ true :=
  ⟨full ok,fun hit => bad ((agrees ok).mp hit)⟩

end JsProof.Test262.JumpSum
