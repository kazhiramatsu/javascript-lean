import Test262IntlDurationTimeArithmetic

/-!
For every generated expression, certify the actual rounded binary64
value, its mathematical integer and the exact normalized-nanosecond
comparison. Neither a power approximation nor a rendering oracle enters
any of these comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open IntlDurationPower (Case Right)
set_option exponentiation.threshold 4096

theorem coarse (g : Bool) (n : Nat) (choice : n = 86400 ∨ n = 3600 ∨ n = 60) :
    Formula.compute g (.coarse n) = some (.ofNat (Formula.nat g (.coarse n))) := by
  rw [Formula.compute,start_exact]
  rcases choice with rfl | rfl | rfl <;> cases g <;> kernel_rfl

def Correct (g : Bool) (k : Period) (f : Formula) :=
  f.compute g = some (f.sample g k).value ∧ Right (f.sample g k)

theorem coarseCase (g : Bool) (k : Period) (n : Nat)
    (choice : n = 86400 ∨ n = 3600 ∨ n = 60)
    (ok : Right (Formula.sample g k (.coarse n))) : Correct g k (.coarse n) :=
  ⟨coarse g n choice,ok⟩

theorem smallCase (g : Bool) (k : Period) (p : Prefix)
    (ok : Right (Formula.sample g k (.multiply p))) :
    ∀ f ∈ [Formula.multiply p,.literal p], Correct g k f := by
  intro f mem
  cases mem with
  | head => exact ⟨multiplied g p,ok⟩
  | tail _ mem =>
    cases mem with
    | head => exact ⟨literal g p,ok⟩
    | tail _ never => cases never

private theorem justOne {g k f} (proof : Correct g k f) :
    ∀ e ∈ [f], Correct g k e := by
  intro x mem
  cases mem with
  | head => exact proof
  | tail _ never => cases never

theorem numbers (g : Bool) (k : Period) : ∀ f ∈ k.forms, Correct g k f := by
  cases k with
  | days => exact justOne (coarseCase g .days 86400 (.inl rfl)
      (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl))
  | hours => exact justOne (coarseCase g .hours 3600 (.inr (.inl rfl))
      (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl))
  | minutes => exact justOne (coarseCase g .minutes 60 (.inr (.inr rfl))
      (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl))
  | seconds => exact justOne (f:=.seconds) ⟨start_exact g,
      by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl⟩
  | milliseconds => exact smallCase g .milliseconds .milli (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl)
  | microseconds => exact smallCase g .microseconds .micro (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl)
  | nanoseconds => exact smallCase g .nanoseconds .nano (by cases g <;> constructor <;> first | unfold NumberOps.Exact; kernel_rfl | kernel_rfl)

def tests (g : Bool) (k : Period) : List Case := k.forms.map (Formula.sample g k)
def batch (g : Bool) (ks : List Period) : List Case := ks.flatMap (tests g)

private theorem prepend (g : Bool) (k : Period) (fs : List Formula)
    (ok : ∀ f ∈ fs, Correct g k f) {cs : List Case} (rest : ∀ c ∈ cs, Right c) :
    ∀ c ∈ fs.map (Formula.sample g k) ++ cs, Right c := by
  induction fs with
  | nil => exact rest
  | cons f fs ih =>
    intro c mem
    cases mem with
    | head => exact (ok _ (.head _)).2
    | tail _ more => exact ih (fun _ m => ok _ (.tail _ m)) _ more

theorem certified (g : Bool) (ks : List Period) :
    ∀ c ∈ batch g ks, Right c := by
  induction ks with
  | nil => intro c mem; cases mem
  | cons k ks ih => exact prepend g k k.forms (numbers g k) ih

end JsProof.Test262.IntlDurationTime
