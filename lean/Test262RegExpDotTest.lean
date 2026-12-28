import ObjectRegExpDotSearch
import Test262RegExpAttempt

/-! A query runs the actual test and exec methods on the original
receiver. Both the code-unit and code-point searches use a proven
specialization of the multiline matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDot
open Objects
open Values (Text Number)
open Objects.RegExpDot (Flags code One admitted one_iff selected matchesAt accurate)
open RegExpCursor (Context)
open RegExpAttempt (Tested assertTest tested)
open StringScripts (World)

structure Literal where
  flags : Text
  deriving Lean.ToExpr

def Literal.mode (p : Literal) : Flags :=
  ⟨p.flags.contains 117,p.flags.contains 115,p.flags.contains 109⟩

def Literal.receiver (p : Literal) : RegExpSyntax.Literal :=
  ⟨code p.mode.allLines,p.flags⟩

structure Query where
  input : Text
  result : Bool
  deriving Lean.ToExpr

def context (p : Literal) (i : ObjectId) : Context := ⟨i,p.receiver.code⟩

def test (p : Literal) (i : ObjectId) (h : World) (q : Query) :=
  if admitted q.input then assertTest p.mode.unicode (context p i) h q.input q.result else none

structure Answered (p : Literal) (i : ObjectId) (h : World) (q : Query) (t : World) : Prop where
  input : One q.input
  anchors : ∀ n, selected p.mode q.input n = matchesAt p.mode q.input
  called : Tested p.mode.unicode (context p i) h q.input q.result t

theorem answered (ok : test p i h q = some t) : Answered p i h q t := by
  rw [test] at ok
  split at ok
  next size =>
    have valid := one_iff.mp size
    exact ⟨valid,accurate valid _,tested ok⟩
  next => cases ok

def checks (p : Literal) (i : ObjectId) : World → List Query → Option World
  | h,[] => some h
  | h,q :: qs => do checks p i (← test p i h q) qs

inductive Checks (p : Literal) (i : ObjectId) : World → List Query → World → Prop where
  | done : Checks p i h [] h
  | next : Answered p i h q u → Checks p i u qs t → Checks p i h (q :: qs) t

theorem checks_ok (ok : checks p i h qs = some t) : Checks p i h qs t := by
  induction qs generalizing h with
  | nil => cases ok;exact .done
  | cons q qs ih =>
    obtain ⟨_,head,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (answered head) (ih tail)

end JsProof.Test262.RegExpDot
