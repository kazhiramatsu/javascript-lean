import Test262RegExpSubclassCaption

/-! Template replacement asserts the post-super counter and exact UTF-16 output. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegExpSubclassReplace
open RegExpSubclass
open RegExpTemplate (text)
open StringScripts (World)
open Values (Text)
open Objects

structure Program where
  thrown : Text
  expectedCalls : Nat
  rows : List Row
  deriving Lean.ToExpr

def methods (s : Text) : Methods := {thrown := s}

def call : ForOf.Call (Text × Nat) := fun tag n h r => do
  if valid r n then
    let (x,u) ← create r.pattern r.flags h
    let (result,t) ← invoke (methods tag.1) x (text r.subject) (text r.replacement) (reset u)
    let msg ← caption n r false
    if Strings.allowed msg && decide (t.extra.ticks.length = tag.2 ∧ result = r.expected) then return t
    none
  else none

def Body : ForOf.Body (Text × Nat) := fun tag n h r t =>
  valid r n = true ∧ ∃ x u result, Created r.pattern r.flags h x u ∧
    Called (methods tag.1) x (text r.subject) (text r.replacement) (reset u) result t ∧
    Observed n tag.2 r false result t

theorem assessed (ok : call thrown n h r = some t) : Body thrown n h r t := by
  unfold call at ok
  split at ok
  next input =>
    obtain ⟨⟨x,u⟩,fresh,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨s,v⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨msg,content,last⟩ := Assign.bind_some_iff.mp rest
    split at last
    next good =>
      cases last
      obtain ⟨allowed,yes⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨input,x,u,s,created fresh,called ran,msg,content,allowed,of_decide_eq_true yes⟩
    next => cases last
  next => cases ok

def plan (p : Program) := ForOf.events true (p.thrown,p.expectedCalls) p.rows
def admissible (p : Program) := Strings.allowed p.thrown && p.expectedCalls ≤ 9007199254740991 && !p.rows.isEmpty

def check (p : Program) := admissible p && (ForOf.run call ForOf.initial (plan p)).isSome

def Verified (p : Program) :=
  Installed ∧ admissible p = true ∧ ∃ t, ForOf.Ran Body ForOf.initial (plan p) t

theorem verified (ok : check p = true) : Verified p :=
  ⟨installed,(Bool.and_eq_true_iff.mp ok).1,
    ForOf.checked assessed (Bool.and_eq_true_iff.mp ok).2⟩

theorem checked (allowed : admissible p = true)
    (done : ForOf.Cuts.Pending call (plan p) ds 0) : check p = true :=
  Bool.and_eq_true_iff.mpr ⟨allowed,ForOf.Cuts.checked done⟩

end JsProof.Test262.RegExpSubclassReplace
