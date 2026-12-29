import Test262GlobalIdentityRun
import Test262GlobalPrimitiveRead

/-!
Only fresh script bindings and arity-zero callbacks are in scope. Each globalThis assertion reads the same name through its two syntactic access paths. A complete restore block and the exact backup identifier are required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalIdentity
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open Constants (Identity Addresses Site)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (numberLit name)
def lex := GlobalVisibility.lex

def throwsStart := [Lexeme.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def throwsEnd := [Lexeme.semi,.rc,.rp,.semi]

def readonly (ts : Tokens) : Option Program := do
  let ⟨.word target,_⟩::⟨.eq,_⟩::rest ← take throwsStart ts | none
  let x ← name (ascii target)
  let (n,tail) ← numberLit rest
  let [] ← take throwsEnd tail | none
  return .readonly x n

def alias (ts : Tokens) : Option Program := do
  let rest ← take ([.word "var",.word "global",.eq,.word "this",.semi] ++ throwsStart) ts
  match rest with
  | ⟨.word "new",_⟩::⟨.word "global",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::tail =>
    let [] ← take throwsEnd tail | none
    return .alias .newWithParens
  | ⟨.word "new",_⟩::⟨.word "global",_⟩::tail =>
    let [] ← take throwsEnd tail | none
    return .alias .newWithoutParens
  | ⟨.word "global",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::tail =>
    let [] ← take throwsEnd tail | none
    return .alias .call
  | _ => none

def assignment (which : Intrinsic) (ts : Tokens) : Option Program := do
  let rest ← take [.word "var",.word which.copy,.eq,.word which.name,.semi,.word "try",.lc,
    .word which.name,.eq] ts
  let (rhs,more) ← numberLit rest
  let [] ← take [.semi,.rc,.word "finally",.lc,.word which.name,.eq,.word which.copy,.semi,.rc] more | none
  return .save which rhs

def equality (left right : List Lexeme) :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ left ++ [.comma] ++ right ++ [.rp,.semi])

def pairs : Tokens → Option (List Text)
  | ⟨.word "var",_⟩::rest => do
    let inside ← take [.word "globalVariable",.eq,.lc,.rc,.semi] rest
    let [] ← equality [.word "globalVariable"]
      [.word "globalThis",.dot,.word "globalVariable"] inside | none
    return []
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::
    ⟨.word a,_⟩::⟨.comma,_⟩::⟨.word "globalThis",_⟩::⟨.dot,_⟩::
    ⟨.word b,_⟩::⟨.rp,_⟩::⟨.semi,_⟩::rest => do
    guard (a = b)
    return ascii a :: (← pairs rest)
  | _ => none

def compare (ts : Tokens) : Option Program := do
  let first ← equality [.word "this"] [.word "globalThis"] ts
  let rest ← equality [.word "globalThis",.dot,.word "globalThis"] [.word "globalThis"] first
  return .compare (← pairs rest)

def parse : Tokens → Option Program
  | ts@(⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::_) => readonly ts
  | ts@(⟨.word "assert",_⟩::_) => compare ts
  | ts@(⟨.word "var",_⟩::⟨.word "global",_⟩::_) => alias ts
  | ts => assignment .object ts <|> assignment .number ts

end JsProof.Test262.GlobalIdentity
