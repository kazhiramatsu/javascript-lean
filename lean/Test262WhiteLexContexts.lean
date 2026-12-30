import Test262WhiteLex
import Test262Reflexivity

/-!
The finite ES whitespace table classifies token gaps, single- and
multi-line comments and raw string content. No lexical test path
is an input to this independent exhaustive check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteLex
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Input Lexeme)
open JsProof.Objects.Assign (bind_some_iff)

open JsProof.Objects.RegExpSpaceTable (canonical listed)
open LiteralSpace (utf8 isLine)

def mark (n : Nat) := Token.mk (.word "y") (isLine n) false

def rawResult (n : Nat) : Option Tokens :=
  if n = 10 ∨ n = 13 then none else some [⟨.str [n],false,false⟩]

def Contexts (n : Nat) : Prop :=
  tokenize (['x'] ++ utf8 n ++ ['y']) = some [⟨.word "x",false,false⟩,mark n] ∧
  tokenize (['/','*'] ++ utf8 n ++ ['*','/','y']) = some [mark n] ∧
  tokenize (['/','/'] ++ utf8 n ++ ['y']) = some (if isLine n then [mark n] else []) ∧
  tokenize (['"'] ++ utf8 n ++ ['"']) = rawResult n

instance (n : Nat) : Decidable (Contexts n) := by
  unfold Contexts;infer_instance

theorem table : canonical.all (fun n => decide (Contexts n)) = true := by kernel_rfl

/-- Each WhiteSpace or LineTerminator separately and in the four lexical goals. -/
theorem contexts (yes : NumericText.space n = true) : Contexts n :=
  of_decide_eq_true (LiteralSpace.each table ((listed n).mp yes))

/-- The strictness bit is independent of the decoded atom. -/
theorem distinguish (q : Char) (yes : q = '\'' ∨ q = '"') :
    tokenize ([q] ++ bytes "use strict" ++ [q]) =
      some [⟨.str [117,115,101,32,115,116,114,105,99,116],false,true⟩] ∧
    tokenize ([q] ++ bytes "use\\u0020strict" ++ [q]) =
      some [⟨.str [117,115,101,32,115,116,114,105,99,116],false,false⟩] ∧
    tokenize ([q] ++ bytes "use str\\\nict" ++ [q]) =
      some [⟨.str [117,115,101,32,115,116,114,105,99,116],false,false⟩] := by
  rcases yes with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.WhiteLex
