import Test262SimpleFormal
import Test262DynamicLengthLex

/-!
Keep each return literal distinct from its strict equality guard. Grouping changes the grammar, not the receiver. The lexer recognizes only a contiguous !== as the inequality marker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ImmediateCalls
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open JsProof.Values (Number)
open TopLevel (varProperty)
open SimpleFormal (Head Created created initial host)

abbrev lex := DynamicLength.lexAll

structure Check where
  actual : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

structure Program where
  named : Check
  anon : Check
  wrapped : Check
  deriving Repr, Lean.ToExpr

def throwFailure (block : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← if block then take [.lc] ts else pure ts
  let ts ← tight (← take [.word "throw"] ts)
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  let ts ← take [.rp,.semi] ts
  if block then take [.rc] ts else pure ts

def readCall (variableName : String) (label : Option String) (group block : Bool)
    (ts : Tokens) : Option (Check × Tokens) := do
  let ts ← take [.word "var",.word variableName,.eq] ts
  let ts ← if group then take [.lp] ts else pure ts
  let ts ← take [.word "function"] ts
  let ts ← match label with
    | some x => take [.word x] ts
    | none => pure ts
  let ts ← take [.lp,.rp,.lc,.word "return"] ts
  let (actual,ts) ← numberToken (← tight ts)
  let ts ← take [.semi,.rc] ts
  let ts ← if group then take [.rp] ts else pure ts
  let ts ← take [.lp,.rp,.semi,.word "if",.lp,.word variableName,.word "#neq"] ts
  let (expected,ts) ← numberToken ts
  let ts ← throwFailure block (← take [.rp] ts)
  pure (⟨actual,expected⟩,ts)

def parse (ts : Tokens) : Option Program := do
  let (a,ts) ← readCall "x" (some "f1") false false ts
  let (b,ts) ← readCall "y" none false true ts
  let (c,[]) ← readCall "z" none true true ts | none
  pure ⟨a,b,c⟩

def Check.holds (q : Check) :=
  decide (q.actual ≤ 2^53) && decide (q.expected ≤ 2^53) && decide (q.actual = q.expected)

def Check.Passed (q : Check) :=
  q.actual ≤ 2^53 ∧ q.expected ≤ 2^53 ∧
    (Number.ofNat q.actual).strictEqual (.ofNat q.expected) = true

theorem Check.exact {q : Check} : q.holds = true ↔ q.Passed := by
  rw [holds,Passed,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨a,b,(Number.strict_int_iff (a := .ofNat q.actual) (b := .ofNat q.expected)
      a b).mpr (congrArg Int.ofNat c)⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,b⟩,Int.ofNat.inj
      ((Number.strict_int_iff (a := .ofNat q.actual) (b := .ofNat q.expected) a b).mp c)⟩

end JsProof.Test262.ImmediateCalls
