import Test262DynamicLengthLaws

/-! Claims on a generated ordinary function. Constructor arguments and
the compiled body determine the installed code before expected lengths
are consulted. The helper branch uses the same saved value before and
after a failed write or deletion. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DynamicLength
open Objects
open DynamicFunction (Code dynamicId prototypeId install dynamicNode Builder)
open DescriptorScripts (prototypeKey)

inductive Action where
  | equal (n : Nat)
  | remove (n : Nat) (expectAbsent : Bool)
  | enumerated (seen : Bool)
  | readOnly (n : Nat)
  | fixedPrototype
  deriving Repr, Lean.ToExpr

structure Program where
  builder : Builder
  action : Action
  deriving Repr, Lean.ToExpr

def Action.helper : Action → Bool
  | .readOnly _ | .fixedPrototype => true
  | _ => false

def Action.check (f : Code) : Action → Bool
  | .equal n | .readOnly n => decide (size f = n)
  | .remove n absent => absent && decide (num 0 ≠ num n)
  | .enumerated seen => !seen
  | .fixedPrototype => true

def Action.Law (f : Code) : Action → Prop
  | .equal n => probe f Assign.lengthKey = some (.normal (num n),install f)
  | .remove n absent => absent = true ∧
      Deletion.Removed (install f) dynamicId Assign.lengthKey (.normal true,erased f) ∧
      (∀ strict, rawDelete f Assign.lengthKey strict = some (.normal true,erased f)) ∧
      ((dynamicNode f).erase Assign.lengthKey).own Assign.lengthKey = none ∧
      FunctionInstance.read (erased f) dynamicId Assign.lengthKey =
        some (.normal (num 0),erased f) ∧ num 0 ≠ num n
  | .enumerated seen =>
      ForIn.Walk ForIn.still (install f) (ForIn.start dynamicId) [] (install f) ∧ seen = false
  | .readOnly n =>
      probe f Assign.lengthKey = some (.normal (num n),install f) ∧
      (∀ trial, Test262.Properties.WriteProbe FunctionInstance.invoke (install f) dynamicId
        Assign.lengthKey (num n) (.object trial) false (install f)) ∧
      Objects.FunctionGate.usable FunctionInstance.callable (install f) (num n) = false ∧
      Harness.strict (.number (.ofNat n)) (.number (.ofNat n)) = true
  | .fixedPrototype =>
      Deletion.Removed (install f) dynamicId prototypeKey (.normal false,install f) ∧
      rawDelete f prototypeKey true = some (.typeError,install f) ∧
      rawDelete f prototypeKey false = some (.normal false,install f) ∧
      probe f prototypeKey = some (.normal (.object prototypeId),install f)

theorem Action.sound {a : Action} {f : Code} (ok : a.check f = true) : a.Law f := by
  cases a with
  | equal n =>
    have eq : size f = n := of_decide_eq_true ok
    subst n
    exact read_size f
  | remove n absent =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨yes,delete_size f,configurable f,(inherited_zero f).1,
      (inherited_zero f).2,of_decide_eq_true no⟩
  | enumerated seen =>
    cases seen with
    | false => exact ⟨hidden f,rfl⟩
    | true => cases ok
  | readOnly n =>
    have eq : size f = n := of_decide_eq_true ok
    subst n
    refine ⟨read_size f,cannot_assign f,non_callable f,(Harness.self _).mpr ?_⟩
    intro bad
    exact Values.Number.natural_not_nan _ (Values.Datum.number.inj bad)
  | fixedPrototype => exact ⟨protected_prototype f,locked f⟩

def start : DynamicFunction.Trace := ⟨[],[]⟩

def check (helper : Bool) (p : Program) : Bool := Id.run do
  let some (.created f,_) := DynamicFunction.construct DynamicFunction.allow start p.builder
    | return false
  return decide (p.action.helper = helper) && decide (size f ≤ 2^53) && p.action.check f

def Verified (helper : Bool) (p : Program) :=
  p.action.helper = helper ∧ ∃ f t, DynamicFunction.Created start p.builder (.created f) t ∧
    (install f).node dynamicId = some (dynamicNode f) ∧
    (dynamicNode f).own Assign.lengthKey = some (DynamicFunction.lengthDesc (size f)) ∧
    (dynamicNode f).own prototypeKey = some (.data (.object prototypeId) true false false) ∧
    (Values.Number.ofNat (size f)).finiteUnits = some (false,size f*2^1074) ∧
    p.action.Law f

theorem verified {helper : Bool} {p : Program} (ok : check helper p = true) :
    Verified helper p := by
  unfold check at ok
  cases built : DynamicFunction.construct DynamicFunction.allow start p.builder with
  | none => rw [built] at ok; cases ok
  | some pair =>
    obtain ⟨c,t⟩ := pair
    rw [built] at ok
    cases c with
    | created f =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨flag,small⟩ := Bool.and_eq_true_iff.mp left
      exact ⟨of_decide_eq_true flag,f,t,DynamicFunction.construct_iff.mp built,
        DynamicFunction.installed f,DynamicFunction.own_length f,own_prototype f,
        DynamicFunction.length_exact f (of_decide_eq_true small),Action.sound right⟩
    | _ => cases ok

end JsProof.Test262.DynamicLength
