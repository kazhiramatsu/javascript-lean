import Test262StringHintFields

/-! Full object declarations and comparisons. Diagnostics may repeat
the conversion in parentheses. Every accepted path skips that branch.
An unexpected catch is a failure, including a different thrown value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

def message (names : List String) (err : Option String) : Tokens → Option Tokens
  | .rp :: tail => blockEnd tail
  | .sign false :: .lp :: .word fn :: .lp :: xs => do
    guard (fn = "String" ∨ fn = "Number")
    let (_,.rp :: .rp :: .rp :: tail) ← argument names xs | none
    blockEnd tail
  | .sign false :: .lp :: .word name :: .rp :: .rp :: tail => do
    guard (err = some name)
    blockEnd tail
  | _ => none

def diagnostic (names : List String) (err : Option String) : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: xs =>
    message names err xs
  | _ => none

def comparison (names : List String) : Reader Action
  | .word "if" :: .lp :: .word "String" :: .lp :: xs => do
    let (a,.rp :: .equal true true :: .text expected :: .rp :: .lc :: tail) ←
      argument names xs | none
    return (.compare a (.normal expected),← diagnostic names none tail)
  | _ => none

def handler (name : String) : Tokens → Option (String × Tokens)
  | .word "catch" :: .lp :: .word err :: .rp :: .lc :: xs => do
    guard (legal err ∧ err ≠ name)
    return (err,xs)
  | _ => none

def attempt (ts : Tokens) : Option Program := do
  let ((name,decl),ts) ← declaration ts
  match ts with
  | .word "String" :: .lp :: .word id :: .rp :: .semi :: xs =>
    guard (id = name)
    let (err,rest) ← handler name (← diagnostic [name] none xs)
    let .word "if" :: .lp :: .lp :: .word e :: .word "instanceof" :: .word "TypeError" ::
      .rp :: .equal true true :: .word "true" :: .rp :: .lc :: tail := rest | none
    guard (e = err)
    let [.rc] ← diagnostic [name] (some err) tail | none
    return [decl,.compare (.binding name) .typeError]
  | xs =>
    let (test,.rc :: tail) ← comparison [name] xs | none
    let (err,rest) ← handler name tail
    let [] ← diagnostic [name] (some err) rest | none
    return [decl,test]

def program (names : List String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,.semi :: tail => program names n tail
  | n+1,ts => do
    if let some ((name,d),tail) := declaration ts then
      return d :: (← program (name :: names) n tail)
    let (x,tail) ← comparison names ts
    return x :: (← program names n tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := Parser.inserted ts
  if let .word "try" :: .lc :: tail := xs then return ← Parser.attempt tail
  let p ← Parser.program [] xs.length xs
  guard (p.any (fun x => match x with | .compare .. => true | _ => false))
  return p

end JsProof.Test262.StringHint
