import Test262OperatorBoxesLex
import Test262TryCatchEnvironment

/-!
Each division punctuator must follow an actual identifier in an expression. Comments consume trivia and /= cannot be split into two tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmYieldIdentifier
open Values (Number Text Datum)
open GeneratorMeta (V num flag unpack repack)
open TryCatch (World fetch write global)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken booleanToken)

def lex := OperatorBoxes.lex

structure Program where
  id : Nat
  first : Text
  second : Text
  left : Nat
  a : Nat
  b : Nat
  g : Nat
  initial : Bool
  assigned : Bool
  expected : Bool
  deriving Repr, Lean.ToExpr

inductive Goal where
  | binding | expression | division
  deriving DecidableEq, Repr, Lean.ToExpr

-- An unescaped yield outside a generator is an IdentifierReference
-- in a non-strict Script. Both reference and binding are early errors
-- in strict code. No directive prologue precedes the first var.
def permits (strict generator : Bool) : Goal → Bool
  | .binding | .expression => !strict && !generator
  | .division => true

def read (strict : Bool) (ts : Tokens) : Option Program := do
  guard (permits strict false .binding)
  let (id,ts) ← numberToken (← take [.word "var",.word "BUGNUMBER",.eq] ts)
  let (first,ts) ← textToken (← take [.semi,.word "var",.word "summary",.eq] ts)
  let (second,ts) ← textToken (← take [.plus] ts)
  let (left,ts) ← numberToken (← take [.semi,.word "var",.word "yield",.eq] ts)
  let (a,ts) ← numberToken (← take [.comma,.word "a",.eq] ts)
  let (b,ts) ← numberToken (← take [.comma,.word "b",.eq] ts)
  let (g,ts) ← numberToken (← take [.comma,.word "g",.eq] ts)
  let (initial,ts) ← booleanToken (← take [.semi,.word "var",.word "yieldParsedAsIdentifier",.eq] ts)
  guard (permits strict false .expression)
  let ts ← take [.semi,.word "yield",.word "/",.word "a",.semi] ts
  let (assigned,ts) ← booleanToken (← take [.word "yieldParsedAsIdentifier",.eq] ts)
  let ts ← take [.semi,.word "b",.word "/",.word "g",.semi] ts
  let (expected,ts) ← booleanToken (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "yieldParsedAsIdentifier",.comma] ts)
  let [] ← take [.rp,.semi] ts | none
  pure ⟨id,first,second,left,a,b,g,initial,assigned,expected⟩

def parse := read false

theorem strict_error (ts : Tokens) : read true ts = none := rfl

theorem slash_division (line : Bool) (tail : List Char) :
    OperatorBoxes.Lex.read line '/' ('a'::tail) =
      some (.symbol (.word "/"),'a'::tail) ∧
    OperatorBoxes.Lex.read line '/' ('g'::tail) =
      some (.symbol (.word "/"),'g'::tail) :=
  ⟨rfl,rfl⟩

theorem slash_comment (line : Bool) (tail : List Char) :
    OperatorBoxes.Lex.read line '/' ('*'::tail) = Runtime.Lex.read false line '/' ('*'::tail) ∧
    OperatorBoxes.Lex.read line '/' ('/'::tail) = Runtime.Lex.read false line '/' ('/'::tail) ∧
    OperatorBoxes.Lex.read line '/' ('='::tail) = none :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.SmYieldIdentifier
