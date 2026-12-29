import Test262GlobalConstructorNew

set_option backward.match.sparseCases false
namespace JsProof.Test262.GlobalConstructor
open Objects
open DescriptorScripts (Modes)

structure Program where
  name : String
  expected : Bool
  args : Input
  throws : Bool
  deriving Repr, Lean.ToExpr

def Program.wanted (p : Program) (n : Nat) : Objects.Completion ObjectId :=
  if p.throws then .typeError else .normal (p.args.next n)

def Program.finish (p : Program) (n : Nat) :=
  if p.throws then p.args.next n else p.args.next n + 1

def accepted (strings : Bool) (p : Program) (k : Kind) :=
  k.strings == strings && supported k p.args &&
    decide (helper k.constructible = some p.expected) && (!k.constructible) == p.throws

def check (_ : Modes) (strings : Bool) (p : Program) : Bool :=
  match lookup p.name with
  | some k => accepted strings p k
  | none => false

def Verified (strings : Bool) (p : Program) : Prop :=
  ∃ k, (Properties.intrinsicArity p.name).isSome = true ∧ resolve p.name = some k ∧
    k.strings = strings ∧ helper k.constructible = some p.expected ∧
    k.constructible = p.expected ∧ ¬ p.throws = p.expected ∧
    ∀ start, EvaluateNew k p.args start (p.wanted start) (p.finish start)

theorem verified {m : Modes} {helper : Bool} {p : Program}
    (ok : check m helper p = true) : Verified helper p := by
  unfold check at ok
  cases found : lookup p.name with
  | none => rw [found] at ok;cases ok
  | some k =>
    rw [found] at ok
    change accepted helper p k = true at ok
    rw [accepted,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,reflects,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨strings,allowed⟩,expected⟩,raised⟩ := ok
    have good : k.constructible = p.expected := Option.some.inj expected
    have status : (!k.constructible) = p.throws := eq_of_beq raised
    obtain ⟨arity,entry⟩ := lookup_exact found
    refine ⟨k,arity,entry,eq_of_beq strings,(reflects _).trans (congrArg some good),good,?_,?_⟩
    · rw [← status,← good]
      cases k.constructible <;> decide
    · intro n
      have built := run_new allowed n
      rw [Program.wanted,Program.finish,← status]
      rw [completion] at built
      cases flag : k.constructible <;> rw [flag] at built <;> exact built

end JsProof.Test262.GlobalConstructor
