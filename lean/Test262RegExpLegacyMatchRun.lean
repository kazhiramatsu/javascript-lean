import Test262RegExpLegacyMachine

/-! The script hoists its declaration before even the direct literal
calls preceding the var statement. An execution consists of the entire
sequence, in order, with the same binding identity throughout. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyMatch
open Objects
open RegExpIterator (globalId)
open RegExpContext (initial)
open PrimitiveHome (key)

structure Program where
  name : Option String
  rows : List Row
  deriving Lean.ToExpr

def start : Option String → Option Frame
  | none => some ⟨.undef,initial⟩
  | some k => do return ⟨.undef,← GlobalVar.introduce globalId initial (key k)⟩

inductive Started : Option String → Frame → Prop where
  | direct : Started none ⟨.undef,initial⟩
  | declared : (∀ strict, GlobalVar.Introduced globalId strict initial (key k) h) →
      Started (some k) ⟨.undef,h⟩

theorem started (ok : start name = some x) : Started name x := by
  cases name with
  | none => cases ok;exact .direct
  | some k =>
    obtain ⟨t,introVar,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .declared (GlobalVar.introduced introVar)

def run (name : Option String) : Frame → List Row → Option Frame
  | t,[] => some t
  | t,r :: rs => do run name (← step name t r) rs

inductive Ran (name : Option String) : Frame → List Row → Frame → Prop where
  | done : Ran name x [] x
  | next : Step name x r y → Ran name y rs z → Ran name x (r::rs) z

theorem ran (ok : run name x rs = some z) : Ran name x rs z := by
  induction rs generalizing x with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨y,head,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped head) (ih rest)

def check (p : Program) :=
  match start p.name with
  | some x => (run p.name x p.rows).isSome
  | none => false

def Verified (p : Program) :=
  ∃ x z, Started p.name x ∧ Ran p.name x p.rows z

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next x begin =>
    cases hit : run p.name x p.rows with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨x,z,started begin,ran hit⟩
  next => cases ok

end JsProof.Test262.RegExpLegacyMatch
