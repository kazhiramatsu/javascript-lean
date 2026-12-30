import Test262TemporalNudgeLimitRead

/-!
Resolve the default units and increment in the prescribed read order.
The default truncation mode is its own reversal for since. Both methods
must reach the far calendar boundary before returning a duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNudgeLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Site Realm Live Ready Caught)
open TemporalPrecision (Pristine Bag Seen)
open TemporalRound (Point Held Created Converted)
open Objects.Temporal.Options (Field Measure Step)
open GeneratorMeta (ascii key V)
open Objects.Temporal.NudgeLimit (largest Failed)
open TopLevel (Env globalWrite)
variable {p : Program} {a b : Point} {r : Realm} {fn i j k : ObjectId}
variable {S : Type} {strict : Bool} {w t z h : World S}

structure Settings (p : Program) : Prop where
  shape : p.left.family = .date ∨ p.left.family = .dateTime ∨ p.left.family = .yearMonth
  same : p.right.family = p.left.family
  method : p.site.target.Listed
  monthly : p.month = true
  allowed : (group p.left.family).contains .month = true
  plan : Options.readOrder .difference p.left.family = some (Options.diff (group p.left.family))
  exact : (Literal.integer p.increment).Exact
  read : Increment.Evaluates (some (.ofNat p.increment)) (some p.increment)
  mode : Rounding.direction p.since .trunc = .trunc

theorem settings (ok : p.allowed = true) : Settings p := by
  simp only [Program.allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨shape,same⟩,method⟩,monthly⟩,allowed⟩,plan⟩,limit,read⟩ := ok
  refine ⟨shape,same,TemporalBuiltin.listed method,monthly,allowed,plan,?_,
    Increment.read_iff.mp read,?_⟩
  · exact Number.int_exact (Nat.le_trans limit (by decide : 1000000000 ≤ 2^53))
  · cases p.since <;> rfl

structure Checked (p : Program) (a b : Point) : Prop where
  settings : Settings p
  left : Converted p.left a
  right : Converted p.right b
  outside : Failed p.left.family a.payload b.payload p.increment

theorem checked (ok : check p = true) : ∃ a b, Checked p a b := by
  obtain ⟨policy,result⟩ := Bool.and_eq_true_iff.mp ok
  cases x : TemporalRound.prepare p.left with
  | none => rw [x] at result; cases result
  | some a =>
    rw [x] at result
    dsimp only [Option.any] at result
    cases y : TemporalRound.prepare p.right <;> rw [y] at result
    · cases result
    exact ⟨a,_,settings policy,TemporalRound.converted x,TemporalRound.converted y,
      NudgeLimit.failed result⟩

structure Access (w : World S) (k : ObjectId) (p : Program) : Prop where
  first : Seen w k p.bag .largestUnit ∧ p.bag.lookup .largestUnit = .undef
  second : Seen w k p.bag .roundingIncrement ∧
    p.bag.lookup .roundingIncrement = .primitive (.number (.ofNat p.increment))
  third : Seen w k p.bag .roundingMode ∧ p.bag.lookup .roundingMode = .undef
  fourth : Seen w k p.bag .smallestUnit ∧ p.bag.lookup .smallestUnit =
    match p.smallest with
    | none => .undef
    | some x => .primitive (.text x)

theorem access (seen : ∀ f, Seen w k p.bag f) : Access w k p := by
  refine ⟨⟨seen _,?_⟩,⟨seen _,?_⟩,⟨seen _,?_⟩,⟨seen _,?_⟩⟩
  all_goals unfold Program.bag; cases p.smallest <;> rfl

end JsProof.Test262.TemporalNudgeLimit
