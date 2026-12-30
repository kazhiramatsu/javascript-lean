import Test262GroupedRefLaws
import Test262OperatorBoxesLex

/-!
Read the full Script, including every parenthesis in each live operand and every skipped diagnostic. The semantic depth lemmas are unbounded. Only the recognizer caps redundant groups.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GroupedRef
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (V key flag str ascii)
open ObjectBox (World)
open AssignmentVariable (initial scope ctx)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take start textToken booleanToken)
abbrev lex := OperatorBoxes.lex

namespace Read

def base : Ref → List Lexeme
  | .missing => [.word "x"]
  | .member => [.word "object",.dot,.word "prop"]

def inner (r : Ref) : Nat → Tokens → Option (Nat × Tokens)
  | 0,t => do pure (0,← take (base r) t)
  | n+1,⟨.lp,_⟩::t => do
    let (d,u) ← inner r n t
    pure (d+1,← take [.rp] u)
  | _+1,t => do pure (0,← take (base r) t)

def group (r : Ref) (t : Tokens) : Option (Nat × Tokens) := do
  let (d,u) ← inner r 10 (← take [.lp] t)
  pure (d+1,← take [.rp] u)

def failure (ts : Tokens) : Option Tokens := do
  let u ← start "throw" (← take [.rp,.lc] ts)
  let (_,u) ← textToken (← take [.word "new",.word "Test262Error",.lp] u)
  pure u

def kind (r : Ref) (ts : Tokens) : Option (Nat × Text × Tokens) := do
  let (d,t) ← group r (← take [.word "if",.lp,.word "typeof"] ts)
  let (x,t) ← textToken (← take [.word "!=="] t)
  let t ← failure t
  let (_,t) ← group r (← take [.plus,.lp,.word "typeof"] t)
  pure (d,x,← take [.rp,.rp,.semi,.rc] t)

def remove (r : Ref) (ts : Tokens) : Option (Nat × Bool × Tokens) := do
  let (d,t) ← group r (← take [.word "if",.lp,.word "delete"] ts)
  let (b,t) ← booleanToken (← take [.word "!=="] t)
  pure (d,b,← take [.rp,.semi,.rc] (← failure t))

end Read

def parse (ts : Tokens) : Option Program := do
  match ts with
  | _::_::⟨.word "delete",_⟩::_ =>
    let (d,b,[]) ← Read.remove .missing ts | none
    pure (.bare d b)
  | _ =>
    let (d1,x,t) ← Read.kind .missing ts
    let t ← take [.word "var",.word "object",.eq,.lc,.rc,.semi] t
    let (d2,b,t) ← Read.remove .member t
    let (d3,y,[]) ← Read.kind .member t | none
    pure (.checks d1 x d2 b d3 y)

end JsProof.Test262.GroupedRef
