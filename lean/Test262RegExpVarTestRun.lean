import ObjectRegExpEmptyAssertion
import Test262RegExpTestCursor

/-! A declared Script variable receives a fresh RegExp. The test
method is called on that same identity. The general theorem about
the parsed matcher is retained alongside the concrete test result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpVarTest
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (Lookup)
open RegExpBirth (Binding Frame declare Declared declared create Created created lookup)
open RegExpModifier (initial)
open RegExpContext (invoke Invoked invoked)
open Objects.RegExpContext (Rule)
open RegExpCore (AnswerId)
open StringScripts (World)
open Objects.RegExpContext.EmptyAssertion (term point result)

structure Program where
  binding : Binding
  positive : Bool
  input : Text
  expected : Bool
  deriving Lean.ToExpr

def run (p : Program) : Option World := do
  let r ← declare initial p.binding.name
  let v ← create r p.binding
  if (RegExpBirth.lookup p.binding.name v.id).check v.realm.heap && decide (v.parsed.rule.body = term p.positive)
  then
    let (.normal answer,t) ← invoke v.parsed.rule v.id .test (.text p.input) v.realm.heap | none
    if answer.isSome = p.expected then some t else none
  else none

def check (p : Program) := (run p).isSome

def AllInputs (rule : Rule) (positive : Bool) :=
  ∀ s v, rule.search s v = if rule.header.start v ≤ List.length s ∧ positive = true
    then some (point (rule.header.start v) s) else none

def Verified (p : Program) := ∃ r v answer t,
  Declared initial p.binding.name r ∧ Created r p.binding v ∧
    (RegExpBirth.lookup p.binding.name v.id).Read v.realm.heap ∧
    v.parsed.rule.body = term p.positive ∧ AllInputs v.parsed.rule p.positive ∧
    Invoked v.parsed.rule v.id .test (.text p.input) v.realm.heap (.normal answer,t) ∧
    answer.isSome = p.expected

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    obtain ⟨r,decl,hit⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨v,made,hit⟩ := Assign.bind_some_iff.mp hit
    split at hit
    next ready =>
      obtain ⟨path,shape⟩ := Bool.and_eq_true_iff.mp ready
      obtain ⟨_,act,hit⟩ := Assign.bind_some_iff.mp hit
      split at hit
      next answer u =>
        split at hit
        next expected =>
          have body := of_decide_eq_true shape
          exact ⟨r,v,answer,u,declared decl,created made,Lookup.read path,body,
            fun s n => result _ _ body n s,invoked act,expected⟩
        next => cases hit
      next => cases hit
    next => cases hit

end JsProof.Test262.RegExpVarTest
