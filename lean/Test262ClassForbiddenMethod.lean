import Test262ClassForbiddenHost

/-!
The fresh method's own names relevant to the query are determined by
MethodDefinition. No caller or arguments own property may be added by an
extension. The ordinary and resumed generator call paths are separate.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

def RestrictedKey.text : RestrictedKey → String
  | .arguments => "arguments"
  | .caller => "caller"

def Method.names (m : Method) : List String :=
  if m.generator then ["length","name","prototype"] else ["length","name"]

def Method.own (m : Method) (k : RestrictedKey) : Bool :=
  m.names.contains k.text

theorem Method.not_own (m : Method) (key : RestrictedKey) : m.own key = false := by
  rw [own,names]
  split <;> cases key <;> rfl

-- Each path has exactly one body entry. The method is always selected via
-- its home object. No extraction, alias, call override or yield is parsed.
inductive Entered (m : Method) : Call → Prop where
  | ordinary : m.generator = false → Entered m ⟨m.installed,.call⟩
  | resumed : m.generator = true → Entered m ⟨m.installed,.next⟩
  | projected : m.generator = true → Entered m ⟨m.installed,.nextValue⟩

theorem enters_iff (m : Method) (c : Call) : c.enters m = true ↔ Entered m c := by
  obtain ⟨r,action⟩ := c
  constructor
  · intro matched
    rw [Call.enters,Bool.and_eq_true] at matched
    have located : r = m.installed := of_decide_eq_true matched.1
    subst r
    cases action with
    | call => exact .ordinary (eq_of_beq matched.2)
    | next => exact .resumed (eq_of_beq matched.2)
    | nextValue => exact .projected (eq_of_beq matched.2)
  · intro entered
    cases entered with
    | ordinary plain | resumed plain | projected plain =>
      rw [Call.enters,Bool.and_eq_true,plain]
      exact ⟨decide_eq_true (Eq.refl m.installed),rfl⟩

def Probe.check : Probe → Bool
  | .direct _ expected => !expected
  | .indirect b => b.check

def Probe.Passed (m : Method) (h : Own) : Probe → Prop
  | .direct key expected => m.own key = expected
  | .indirect b => (b.execute h).Passed b.expected

def Program.check (p : Program) : Bool :=
  p.scoped && p.call.enters p.method &&
  decide (p.initial < 9007199254740991) &&
  decide (p.initial+1 = p.final) && p.probe.check

structure Finished (p : Program) (h : Own) : Prop where
  names : p.scoped = true
  invocation : Entered p.method p.call
  assertions : p.probe.Passed p.method h
  exactRange : p.initial < 9007199254740991
  count : p.initial+1 = p.final

theorem Program.finished {p : Program} (ok : p.check = true) (strict : Bool) {h : Own}
    (allowed : h.Allowed strict p.method.strict) : Finished p h := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨scope,call⟩,small⟩,count⟩,test⟩ := ok
  refine ⟨scope,(enters_iff _ _).mp call,?_,of_decide_eq_true small,of_decide_eq_true count⟩
  cases probe : p.probe with
  | direct k b =>
    rw [probe,Probe.check,Bool.not_eq_true'] at test
    rw [Probe.Passed,p.method.not_own,test]
  | indirect a =>
    rw [probe,Probe.check] at test
    exact Indirect.correct test h (allowed.2 (indirect_strict scope probe))
end JsProof.Test262.Classes.Restricted
