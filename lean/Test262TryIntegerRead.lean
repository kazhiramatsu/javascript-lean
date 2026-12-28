import Test262TryIntegerRun
import Test262ThrowValueLex

/-!
Only the stated binding declarations are admitted. In particular INVALID_INTEGER_VALUE is never initialized. The ReferenceError is independent of the skipped string operand. Decimal literals use the complete coefficient and scale for nearest-even binary64 conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryInteger
open JsProof.Test262.Runtime (Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open AsyncFromSync (take start tight numberToken booleanToken textToken)
open Values (Number)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '|','|'::'='::_ | '!','='::'='::_ => none
  | '|','|'::cs => some (.symbol (.word "||"),cs)
  | '!','='::cs => some (.symbol (.word "!="),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | k+1,line,c::cs => do
    if digit c then
      let (xs,tail) ← ObjectBox.Scanner.numeric c cs
      pure (ObjectBox.Scanner.emit line xs (← scan k false tail))
    else
      let (p,tail) ← piece line c cs
      pure (p.emit line (← scan k p.after tail))

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "tryInteger" "unsupported numeric constructor token"

def failure (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "new",.word "Test262Error",.lp] (← start "throw" ts)
  let (_,ts) ← textToken ts
  let (_,ts) ← textToken (← take [.plus,.word "i",.plus] ts)
  take [.rp,.semi] ts

def constructorBody (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "Integer",.lp,.word "value",.comma,
    .word "exception",.rp,.lc,.word "try",.lc,
    .word "this",.dot,.word "value",.eq,.word "checkValue",.lp,.word "value",.rp,.semi,
    .word "if",.lp,.word "exception",.rp] ts
  let ts ← failure ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "this",.dot,.word "value",.eq,.word "e",.dot,.word "toString",.lp,.rp,.semi,
    .word "if",.lp,.bang,.word "exception",.rp] ts
  let ts ← failure ts
  take [.increment,.semi,.rc] (← tight (← take [.rc,.word "i"] ts))

def validator (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "checkValue",.lp,.word "value",.rp,.lc,
    .word "if",.lp,.word "Math",.dot,.word "floor",.lp,.word "value",.rp,
    .word "!=",.word "value",.word "||",.word "isNaN",.lp,.word "value",.rp,.rp,.lc] ts
  let ts ← take [.lp,.word "INVALID_INTEGER_VALUE",.plus] (← start "throw" ts)
  let (_,ts) ← textToken ts
  let ts ← take [.plus,.word "value",.rp,.semi,.rc,.word "else",.lc] ts
  take [.word "value",.semi,.rc,.rc] (← start "return" ts)

def argument (ts : Tokens) : Option (Number × Tokens) := do
  if let some tail := take [.word "Math",.dot,.word "LN2"] ts then
    pure (Constants.Positive.ln2.value,tail)
  else
    let (.number x,tail) ← ThrowValue.literal ts | none
    pure (x,tail)

def calls : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | 0,_ => none
  | k+1,ts => do
    let (x,ts) ← argument (← take [.word "new",.word "Integer",.lp] ts)
    let (b,ts) ← booleanToken (← take [.comma] ts)
    pure (⟨x,b⟩::(← calls k (← take [.rp,.semi] ts)))

def parse (ts : Tokens) : Option Program := do
  let (first,ts) ← numberToken (← take [.word "var",.word "i",.eq] ts)
  let ts ← constructorBody (← take [.semi] ts)
  let cs ← calls 32 (← validator ts)
  guard (!cs.isEmpty)
  pure ⟨first,cs⟩

end JsProof.Test262.TryInteger
