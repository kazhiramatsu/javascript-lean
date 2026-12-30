import Test262DenseLoop
import ObjectRegExpBufferSyntax

/-! The same SyntaxError class can arise from two distinct grammars.
With the proposal an Assertion cannot receive the quantifier.
In the edition baseline the initial Unicode identity escape is invalid.
The messages only concatenate primitive strings, all length bounded. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpBufferQuantifier
open Objects RegExpBuffer
open Values (Text)
open Negative.RegExp (Permitted)

structure Program where
  assertions : List Text
  quantifiers : List Text
  flags : Text
  before : Text
  after : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def message (p : Program) (s q : Text) := p.before ++ (s ++ q) ++ p.after

def Rejected (p : Program) (s q : Text) :=
  (message p s q).length ≤ 9007199254740991 ∧
  Orphaned (s ++ q) p.flags ∧
  ∃ a : Anchor, s ++ q = a.units ++ q ∧ Unicode p.flags ∧
    RegExpStrict.Violation ['\\',a.letter] (.legacy true .identityEscape) ∧
    ∀ strict, ¬Permitted strict (.legacy true .identityEscape)

def failed (p : Program) (s q : Text) :=
  decide ((message p s q).length ≤ 9007199254740991) && unicode p.flags &&
  (lone s).isSome && quantifier q

theorem failed_sound {p s q} (ok : failed p s q = true) : Rejected p s q := by
  obtain ⟨pre,suffix⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨limits,head⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨size,mode⟩ := Bool.and_eq_true_iff.mp limits
  cases key : lone s with
  | none => rw [key] at head;cases head
  | some a =>
    exact ⟨of_decide_eq_true size,orphaned mode key suffix,a,
      (by rw [lone_iff.mp key]),unicode_sound mode,baseline a,no_identity a⟩

def Inner (p : Program) (s : Text) :=
  DenseLoop.Run (Rejected p s) p.quantifiers 0 p.quantifiers.length

def Verified (p : Program) :=
  p.assertions.length ≤ 4294967295 ∧ p.quantifiers.length ≤ 4294967295 ∧
  DenseLoop.Run (Inner p) p.assertions 0 p.assertions.length

def check (p : Program) :=
  decide (p.assertions.length ≤ 4294967295 ∧ p.quantifiers.length ≤ 4294967295) &&
    p.assertions.all (fun s => p.quantifiers.all (failed p s))

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  obtain ⟨sizes,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,q⟩ := of_decide_eq_true sizes
  exact ⟨a,q,DenseLoop.all a (fun _ inner =>
    DenseLoop.all q (fun _ hit => failed_sound hit) inner) rows⟩

end JsProof.Test262.RegExpBufferQuantifier
