import Test262IntlCanonicalSyntax
import Test262SymbolIdentity

/-!
Read complete error arrays with one identity per singleton literal.
Only a single dynamically created symbol may occur in a batch. Accept
a restricted throw statement either with a semicolon or before }.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCanonicalEffects
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
open IntlCanonical.Read (callee array)
open IntlConstruction.Read (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Bad where
  | nullValue | nullItem | undef | yes | nan | num (n : Nat) | symbol (description : Text)
  deriving Repr, Lean.ToExpr

inductive Program where
  | reject (ranges : List Text) (types : List Bad)
  | getter (a : Text)
  | proxy (a b : Text)
  | change (a b : Text) (expected : List Text)
  | inherit (description tag expected : Text)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .change .. | .inherit .. => true
  | _ => false

namespace Read
def bad : Tokens → Option (Bad × Tokens)
  | ⟨.word "null",_⟩::t => some (.nullValue,t)
  | ⟨.lb,_⟩::⟨.word "null",_⟩::⟨.rb,_⟩::t => some (.nullItem,t)
  | ⟨.lb,_⟩::⟨.word "undefined",_⟩::⟨.rb,_⟩::t => some (.undef,t)
  | ⟨.lb,_⟩::⟨.word "true",_⟩::⟨.rb,_⟩::t => some (.yes,t)
  | ⟨.lb,_⟩::⟨.word "NaN",_⟩::⟨.rb,_⟩::t => some (.nan,t)
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t => some (.num n,t)
  | t => do
    let ⟨.str description,_⟩::t ← take [.lb,.word "Symbol",.lp] t | none
    return (.symbol description,← take [.rp,.rb] t)

def types : Nat → Bool → Tokens → Option (List Bad × Tokens)
  | 0,_,_ => none
  | n+1,used,t => do
    let (entry,t) ← bad t
    let next := match entry with | .symbol _ => true | _ => false
    guard (!(used && next))
    if let ⟨.rb,_⟩::t := t then return ([entry],t)
    let (xs,t) ← types n (used || next) (← take [.comma] t)
    return (entry::xs,t)

def statement (varName error : String) :=
  [.word "assert",.dot,.word "throws",.lp,.word error,.comma,.word "function",.lp,.rp,.lc] ++
    callee ++ [.lp,.word varName,.rp,.semi,.rc,.rp,.semi]

def loop (name item error : String) : List Lexeme :=
  [.semi,.word name,.dot,.word "forEach",.lp,.word "function",.lp,.word item,.rp,.lc] ++
    statement item error ++ [.rc,.rp,.semi]

def reject (ts : Tokens) : Option Program := do
  let (xs,t) ← array (← take [.word "var",.word "rangeErrorCases",.eq] ts)
  let (ys,t) ← types 24 false (← take (loop "rangeErrorCases" "re" "RangeError" ++
    [.word "var",.word "typeErrorCases",.eq,.lb]) t)
  let [] ← take (loop "typeErrorCases" "te" "TypeError") t | none
  return .reject xs ys

def raises : Tokens → Option Tokens
  | ⟨.word "throw",_⟩::⟨.word "new",false⟩::t => do
    let t ← take [.word "Test262Error",.lp,.rp] t
    take [.semi,.rc] t <|> take [.rc] t
  | _ => none
end Read
end JsProof.Test262.IntlCanonicalEffects
