import Test262StringContextReplaceExec

/-! A strict equality check on primitive text is reached only
after ordinary method lookup, symbol dispatch, the real match
and replacement template expansion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.StringContextReplace
open Objects
open Values (Text)
open StringScripts (World State operations)
open RegExpProtocol (Instance)
open Objects.RegExpContext (Rule)
open JsProof.Test262.RegExpContext (Literal)
open StringMatchIterator (builtinExec)

open StringPatternBorrow (initial)
open StringPatternReplace (locate located Located invoke invoked Invoked text)

structure Program where
  subject : Text
  spelling : String
  replacement : Text
  expected : Text
  deriving Lean.ToExpr

def compile (name : String) : Option Literal := do
  let p ← RegExpContext.literal name
  guard (p.flags.isEmpty && p.rule.body.caseSensitiveOnly && p.rule.count ≤ 16)
  return p

theorem bounded (ok : compile name = some p) :
    RegExpContext.literal name = some p ∧ p.rule.body.upper ≤ p.rule.count ∧
      p.rule.count = p.rule.body.slots.length := by
  unfold compile at ok
  obtain ⟨l,valid,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨valid,RegExpContext.bounded valid⟩

def execute (p : Program) := do
  let l ← compile p.spelling
  let (r,h) := StringPattern.create (header l) initial
  let u ← locate p.subject h
  invoke (ops r l.rule) r u p.subject (text p.replacement)

def check (p : Program) : Bool :=
  match execute p with
  | none => false
  | some (out,_) => decide (out = p.expected)

def Verified (p : Program) :=
  ∃ l r h u t, compile p.spelling = some l ∧
    l.rule.body.upper ≤ l.rule.count ∧ l.rule.count = l.rule.body.slots.length ∧
    StringPattern.Created (header l) initial r h ∧
    slots r l.rule r.context.id = some l.rule ∧ Located p.subject h u ∧
    Invoked (ops r l.rule) r u p.subject (text p.replacement) p.expected t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  split at ok
  next => cases ok
  next s t ran =>
    have eq := of_decide_eq_true ok
    subst s
    unfold execute at ran
    obtain ⟨l,compiled,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨u,read,call⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,bounds,count⟩ := bounded compiled
    exact ⟨l,_,_,u,t,compiled,bounds,count,StringPattern.created _ _,chosen _ _,
      located read,invoked call⟩

end JsProof.Test262.StringContextReplace
