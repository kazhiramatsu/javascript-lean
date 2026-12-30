import Test262SmStrictWritesOperation

/-!
The returned function's simple formal list determines its length. The string builder records all cooked literal fragments and the inserted operand. Each complete result is parsed again under the direct eval goal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSlots
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open SmStrictWrites (Store calls hooks props deletion pureExpr)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

inductive Factory where
  | returned (arity : Nat)
  | argument (before after : Text)
  deriving Repr, Lean.ToExpr

def Factory.code (f : Factory) (expr : Text) : Text :=
  match f with
  | .returned _ => expr
  | .argument before after => before ++ expr ++ after

structure RequestRow where
  expression : Text
  loose : SmStrictBehavior.Want
  strict : SmStrictBehavior.Want
  deriving Repr, Lean.ToExpr

def RequestRow.expand (f : Factory) (r : RequestRow) : Row :=
  ⟨f.code r.expression,r.loose,r.strict⟩

structure Program where
  factory : Factory
  tests : List RequestRow
  deriving Repr, Lean.ToExpr

def returned (ts : Tokens) : Option (Factory × Tokens) := do
  let t ← take [.word "fn",.lp,.rp,.lc,.word "return"] ts
  let t ← take [.word "function",.lp] (← tight t)
  let (n,t) ←
    if let some s := take [.word "a",.comma,.word "b",.comma,.word "c"] t then pure (3,s)
    else if let some s := take [.word "a",.comma,.word "b"] t then pure (2,s)
    else if let some s := take [.word "a"] t then pure (1,s)
    else pure (0,t)
  let t ← finish (← take [.rp,.lc,.rc] t)
  pure (.returned n,← take [.rc] t)

-- The builder concatenates one or more cooked literals on either
-- side of expr. Consume the entire suffix, including line breaks
-- between plus signs, before accepting the surrounding parenthesis.
def literalTail : Nat → Tokens → Option (Text × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← textToken t
    if let some rest := take [.plus] t then
      let (w,t) ← literalTail n rest
      return (v ++ w,t)
    pure (v,t)

def argumentParts : Nat → Tokens → Option (Factory × Tokens)
  | 0,_ => none
  | n+1,⟨.word "expr",_⟩::t => do
    let (tail,t) ← literalTail n (← take [.plus] t)
    pure (.argument [] tail,t)
  | n+1,t => do
    let (head,t) ← textToken t
    let (.argument prefixText tail,t) ← argumentParts n (← take [.plus] t) | none
    pure (.argument (head ++ prefixText) tail,t)

def argument (ts : Tokens) : Option (Factory × Tokens) := do
  let t ← take [.word "callFunctionBody",.lp,.word "expr",.rp,.lc,.word "return"] ts
  let (f,t) ← argumentParts (t.length+1) (← take [.lp] (← tight t))
  let t ← finish (← take [.rp] t)
  pure (f,← take [.rc] t)

def row (f : Factory) (ts : Tokens) : Option (RequestRow × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "testLenientAndStrict",.lp] ts
  let (expr,t) ← match f with
    | .returned _ => textToken t
    | .argument .. => do
      let (expr,t) ← textToken (← take [.word "callFunctionBody",.lp] t)
      pure (expr,← take [.rp] t)
  let (a,t) ← SmStrictBehavior.expectation (← take [.comma] t)
  let (b,t) ← SmStrictBehavior.expectation (← take [.comma] t)
  pure (⟨expr,a,b⟩,← finish (← take [.rp,.comma,.word "true",.rp] t))

def rows (f : Factory) : Nat → Tokens → Option (List RequestRow)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (r,t) ← row f t
    pure (r::(← rows f n t))

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function"] ts
  let (f,t) ← returned t <|> argument t
  pure ⟨f,← rows f (t.length+1) t⟩

def Program.requests (p : Program) := p.tests.map (RequestRow.expand p.factory)

theorem expanded (f : Factory) {r : RequestRow} {rs : List RequestRow} (seen : r ∈ rs) :
    RequestRow.expand f r ∈ rs.map (RequestRow.expand f) := by
  induction seen with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem applied {p : Program} {r} (seen : r ∈ p.tests) :
    RequestRow.expand p.factory r ∈ p.requests := expanded p.factory seen

end JsProof.Test262.SmStrictSlots
