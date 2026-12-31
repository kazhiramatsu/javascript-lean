import Test262RegExpGuardedArray
import ObjectRegExpShortInput

/-! The regexp literal carries either a mandatory single-unit repetition
followed by literal characters, or a lookahead followed by mandatory dots.
A displayed literal passed back as a String gets two new slash atoms. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)

inductive Use where
  | testing (letter : Nat)
  | direct
  | print (letter : Nat)
  deriving Repr, Lean.ToExpr

structure Bounds where
  minimum : Nat
  maximum : Option Nat
  deriving Repr, Lean.ToExpr

structure Probe where
  mode : Use
  source : Text
  count : Bounds
  suffix : Text
  subject : Text
  deriving Repr, Lean.ToExpr

def word : Text → Term
  | [] => .basic .empty
  | c :: cs => .seq (unit c) (word cs)

def repeated (p : Probe) (part : Term) :=
  leading p.count.minimum p.count.maximum true part (word p.suffix)

def expression (p : Probe) : Term :=
  match p.mode with
  | .testing c => repeated p (unit c)
  | .direct => repeated p .dot
  | .print c =>
    .seq (.modify {} {} (.ahead true (unit c))) (repeated p .dot)

def pattern (p : Probe) :=
  match p.mode with
  | .print _ => RegExpShortInput.frame (expression p)
  | _ => expression p

def code (p : Probe) : Rule := ⟨pattern p,0,false,false,{}⟩

def Probe.valid (p : Probe) :=
  (Strings.allowed p.source && Strings.allowed p.subject) &&
    ((match p.count.maximum with
      | none => true
      | some n => decide (p.count.minimum ≤ n)) &&
     (match p.mode with
      | .print _ => p.subject.isEmpty
      | _ => decide (p.subject.length < p.count.minimum)))

structure Ready (p : Probe) : Prop where
  source : Text.Representable p.source
  subject : Text.Representable p.subject
  bounds : Enough p.count.minimum p.count.maximum
  search : ∀ start, (code p).Selected p.subject start none

theorem ready {p : Probe} (ok : p.valid = true) : Ready p := by
  obtain ⟨inputs,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨source,subject⟩ := Bool.and_eq_true_iff.mp inputs
  obtain ⟨range,short⟩ := Bool.and_eq_true_iff.mp rest
  have valid : Enough p.count.minimum p.count.maximum := by
    intro n top
    rw [top] at range
    exact of_decide_eq_true range
  refine ⟨Strings.allowed_iff.mp source,Strings.allowed_iff.mp subject,valid,?_⟩
  intro start
  cases branch : p.mode with
  | testing c =>
    rw [branch] at short
    refine RegExpShortInput.rejected (lo := p.count.minimum) (hi := p.count.maximum)
      (greedy := true) (part := unit c) (tail := word p.suffix) ?_
      (RegExpShortInput.unitConsumes _ _ _) valid (of_decide_eq_true short) _
    rw [code,pattern,expression,branch]
    rfl
  | direct =>
    rw [branch] at short
    refine RegExpShortInput.rejected (lo := p.count.minimum) (hi := p.count.maximum)
      (greedy := true) (part := .dot) (tail := word p.suffix) ?_
      (RegExpShortInput.dotConsumes _ _) valid (of_decide_eq_true short) _
    rw [code,pattern,expression,branch]
    rfl
  | print c =>
    rw [branch] at short
    have empty : p.subject = [] := by
      cases e : p.subject with
      | nil => rfl
      | cons => rw [e] at short; cases short
    rw [empty]
    apply RegExpContext.search_iff.mp
    apply RegExpShortInput.framed (middle := expression p)
    rw [code,pattern,branch]

end JsProof.Test262.RegExpGuarded
