import Test262StringRepeatLoopSteps

/-! The comparison uses the established String.prototype.repeat
execution including its ordered receiver and count conversions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringRepeatLoop
open Objects
open Strings.Build (Method Fits copies copies_step copies_length copies_valid)
open StringScripts (World)
open Values (Number Text)

def text (s : Text) := Value.primitive (.text s)
def number (n : Nat) := Value.primitive (.number (.ofNat n))

def Repeated (s : Text) (n : Nat) (out : Text) :=
  StringBuild.Listed .times ∧ ∀ h : World,
    Method.times.run ArraySearch.limit StringScripts.operations h (text s) [number n] =
      some ⟨.value out,h,[.text (text s) (.normal s),
        .number (number n) (.normal (.ofNat n))]⟩

structure Admitted (s : Text) (n : Nat) : Prop where
  input : Text.Representable s
  count : Small n
  precise : ArraySearch.truncate (.ofNat n) = .natural n
  bound : FitsAt s n

variable {s : Text} {n : Nat}

theorem repeats (ok : Admitted s n) : Repeated s n (copies s n) := by
  refine ⟨StringBuild.specified _,fun h => Strings.Build.times_iff.mpr
    ⟨rfl,s,h,.ofNat n,n,?_,?_,ok.precise,ok.bound,rfl,rfl⟩⟩
  · have allow := Strings.allowed_iff.mpr ok.input
    refine Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) ?_)
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    exact ite_eq_left allow
  · rfl

theorem agree (ok : Admitted s n) :
    ∃ t, Loop s n initial n t ∧ t.counter = .ofNat n ∧ Repeated s n t.text ∧
      ∀ k u, Loop s n initial k u → k = n ∧ u = t := by
  have run := from_zero ok.input.1 ok.count ok.bound
  exact ⟨_,run,rfl,repeats ok,fun _ _ actual => actual.unique run⟩

def supported (s : Text) (n : Nat) :=
  Strings.allowed s && decide (n ≤ 2^53) &&
    decide (ArraySearch.truncate (.ofNat n) = .natural n) &&
    decide (s.length * n ≤ min ArraySearch.limit ArraySearch.limit)

theorem admitted (ok : supported s n = true) : Admitted s n := by
  rw [supported,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Strings.allowed_iff,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

end JsProof.Test262.StringRepeatLoop
