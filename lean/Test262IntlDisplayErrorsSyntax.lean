import Test262IntlConstructionSyntax

/-!
Each assertion must contain a direct construction. Capture the
actual string, null or dense array of strings passed at its option
site. Assertion descriptions stay ordinary literal strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayErrors
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

inductive Argument where
  | primitive (value : Objects.Value)
  | array (items : List Text)
  deriving Repr, Lean.ToExpr

structure Program where
  missing : Bool
  reuse : Bool
  name : String
  seed : Bool
  prior : List Objects.Value
  final : List Text
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (ascii)

def start (error : String) (ts : Tokens) := do
  let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,
    .word error,.comma,.lp,.rp] ts | none
  take [.lc,.word "new",.word "Intl",.dot,.word "DisplayNames",.lp,.str (ascii "en"),.comma] t

def finish (ts : Tokens) := do
  let ⟨.str _,_⟩::t ← take [.rp,.semi,.rc,.comma] ts | none
  take [.rp,.semi] t

def required (ts : Tokens) := do
  let t ← finish (← take [.word "undefined"] (← start "TypeError" ts))
  let t ← finish (← take [.lc,.rc] (← start "TypeError" t))
  finish (← take [.lc,.word "type",.colon,.word "undefined",.rc] (← start "TypeError" t))

def items : Nat → Tokens → Option (List Text × Tokens)
  | _,⟨.rb,_⟩::t => some ([],t)
  | n+1,⟨.str text,_⟩::t => do
    if let ⟨.rb,_⟩::t := t then return ([text],t)
    let ⟨.comma,_⟩::t := t | none
    let (xs,t) ← items n t
    return (text::xs,t)
  | _,_ => none

def argument : Tokens → Option (Argument × Tokens)
  | ⟨.str s,_⟩::t => some (.primitive (.primitive (.text s)),t)
  | ⟨.word "null",_⟩::t => some (.primitive (.primitive .null),t)
  | ⟨.lb,_⟩::t => do
    let (xs,t) ← items t.length t
    return (.array xs,t)
  | _ => none

def repeatCall (ts : Tokens) := do
  finish (← take [.word "options"] (← start "RangeError" ts))

def literal (ts : Tokens) : Option (String × Bool × Argument × Tokens) := do
  let ⟨.word name,_⟩::⟨.colon,_⟩::t ← take [.lc] (← start "RangeError" ts) | none
  let (v,t) ← argument t
  if let some rest := take [.comma,.word "type",.colon,.str (ascii "language"),.rc] t then
    return (name,true,v,← finish rest)
  return (name,false,v,← finish (← take [.rc] t))

end Read
end JsProof.Test262.IntlDisplayErrors
