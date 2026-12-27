import Test262FunctionForbiddenParse

/-!
A fresh, statically selected function is invoked exactly once. Calls
through a generator binding suspend before the first body instruction.
The first next request evaluates the full body because it has no yields.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
def Binding.keys (f : Binding) : List String :=
  match f.shape with
  | .arrow => ["length","name"]
  | .ordinary | .generator => ["length","name","prototype"]

def Binding.own (f : Binding) (key : RestrictedKey) : Bool :=
  f.keys.contains key.text

-- These describe the unextended own names. The restriction on extensions
-- is available for ordinary source functions only with a strict body.
theorem Binding.not_own (f : Binding) (key : RestrictedKey) : f.own key = false := by
  rw [own,keys]
  cases f.shape <;> cases key <;> rfl

inductive Entry : Shape → Suffix → Prop where
  | ordinary : Entry .ordinary .call
  | arrow : Entry .arrow .call
  | resumed : Entry .generator .next
  | projected : Entry .generator .nextValue

def enters : Shape → Suffix → Bool
  | .ordinary,.call | .arrow,.call | .generator,.next | .generator,.nextValue => true
  | _,_ => false

theorem enters_iff (shape : Shape) (action : Suffix) :
    enters shape action = true ↔ Entry shape action := by
  constructor
  · intro ok
    cases shape <;> cases action <;> first | constructor | cases ok
  · intro ok
    cases ok <;> rfl

def checked (f : Binding) (h : Own) : Probe → Prop
  | .direct key expected => f.own key = expected
  | .indirect body => (body.execute h).Passed body.expected

def Program.check (p : Program) : Bool :=
  p.scoped && enters p.binding.shape p.suffix &&
  decide (p.initial < 9007199254740991) &&
  decide (p.initial+1 = p.final) && p.probe.check

structure Finished (p : Program) (h : Own) : Prop where
  names : p.scoped = true
  invocation : Entry p.binding.shape p.suffix
  assertions : checked p.binding h p.probe
  exactRange : p.initial < 9007199254740991
  count : p.initial+1 = p.final

theorem Program.finished {p : Program} (ok : p.check = true) (strict : Bool) {h : Own}
    (allowed : h.Allowed strict (strict || p.binding.directive)) : Finished p h := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨scope,call⟩,small⟩,count⟩,test⟩ := ok
  refine ⟨scope,(enters_iff _ _).mp call,?_,of_decide_eq_true small,of_decide_eq_true count⟩
  cases probe : p.probe with
  | direct k b =>
    rw [probe,Probe.check,Bool.not_eq_true'] at test
    rw [checked,p.binding.not_own,test]
  | indirect a =>
    rw [probe,Probe.check] at test
    have active : (strict || p.binding.directive) = true := by
      rw [indirect_strict scope probe,Bool.or_true]
    exact Indirect.correct test h (allowed.2 active)
end JsProof.Test262.FunctionRestricted
