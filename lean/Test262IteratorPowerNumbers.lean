import Test262IteratorPowerRules

/-! A diagnostic condition only. The exact natural powers are
comparison targets. No default approximation of ** is assumed. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorPower
open Objects
open Objects.Compound.Power (Engine ExactAt Inputs)
open Values (Number Datum)
open GeneratorMeta (num V)

structure Program where
  input : Input
  expected : List Datum
  deriving Lean.ToExpr, Repr

def claimed (p : Program) := p.expected.map Objects.Value.primitive

def targets (p : Input) : List V :=
  [num (p.first ^ p.exponent),num p.second,num (p.third ^ p.exponent),.undef]

def check (p : Program) := decide (claimed p = targets p.input)

def Accepted (p : Program) (e : Engine) := observe e p.input = some (claimed p)

def Exact (p : Input) (e : Engine) :=
  ExactAt e p.first p.exponent ∧ ExactAt e p.third p.exponent

theorem number_assertion (x y : Number) :
    fromNumber x = fromNumber y ↔ x.sameValue y = true := by
  rw [Number.sameValue_iff]
  exact ⟨fun h => Datum.number.inj (Objects.Value.primitive.inj h),congrArg _⟩

theorem conditional {p} (ok : check p = true) (e : Engine) :
    Accepted p e ↔ Exact p.input e := by
  have eq : claimed p = targets p.input := of_decide_eq_true ok
  rw [Accepted,progression,eq,Option.some.injEq]
  constructor
  · intro hit
    obtain ⟨x,rest⟩ := List.cons.inj hit
    have z := (List.cons.inj (List.cons.inj rest).2).1
    exact ⟨Datum.number.inj (Objects.Value.primitive.inj x),
      Datum.number.inj (Objects.Value.primitive.inj z)⟩
  · rintro ⟨x,z⟩
    unfold ExactAt at x z
    unfold output
    rw [x,z]
    rfl

def sample : Input := ⟨1,2,3,2⟩
def adjacent := Number.ofBits 0x4022000000000001

def policy (base : Engine) (v : Number) : Engine := fun x n =>
  if x = .ofNat 1 ∧ n = .ofNat 2 then .ofNat 1
  else if x = .ofNat 3 ∧ n = .ofNat 2 then v else base x n

theorem unaffected (base : Engine) (v x n : Number)
    (first : ¬(x = .ofNat 1 ∧ n = .ofNat 2)) (third : ¬(x = .ofNat 3 ∧ n = .ofNat 2)) :
    policy base v x n = base x n := by rw [policy,ite_eq_right first,ite_eq_right third]

theorem representable : Inputs 1 2 ∧ Inputs 3 2 := ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩

theorem one_bit :
    (Number.ofNat 9).bits = 0x4022000000000000 ∧ adjacent.bits = 0x4022000000000001 ∧
    adjacent ≠ Number.ofNat 9 := by decide +kernel

theorem contrast (base : Engine) :
    Exact sample (policy base (.ofNat 9)) ∧ ¬Exact sample (policy base adjacent) := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro approximate
  exact one_bit.2.2 approximate.2

structure Findings (p : Program) : Prop where
  shape : p.input = sample
  expected : claimed p = targets p.input
  memory : ∀ e, Executed e p.input (output e p.input)
  condition : ∀ e, Accepted p e ↔ ExactAt e 1 2 ∧ ExactAt e 3 2
  alternatives : ∀ base, Accepted p (policy base (.ofNat 9)) ∧ ¬Accepted p (policy base adjacent)

theorem findings {p} (ok : check p = true) (shape : p.input = sample) : Findings p := by
  refine ⟨shape,of_decide_eq_true ok,fun e => executed e _,?_,?_⟩
  · intro e
    rw [conditional ok,shape]
    rfl
  · intro base
    rw [conditional ok,conditional ok,shape]
    exact contrast base

end JsProof.Test262.IteratorPower
