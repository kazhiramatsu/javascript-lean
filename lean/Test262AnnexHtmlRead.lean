import Test262AnnexHtmlProgram
import Test262BindingLex
import Test262Source

/-!
A two-digit HexIntegerLiteral must be contiguous. Runtime tokens keep
the line terminator before each token, including inside block comments,
so a newline after throw cannot be erased by the assertion reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexHtml
open Values (Text)

open Destructuring.Read (take)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'0'::'x'::a::b::cs => do
    let hi ← NumericText.digit 16 a.toNat
    let lo ← NumericText.digit 16 b.toNat
    guard (!cs.head?.any idPart)
    return ⟨.number (hi * 16 + lo),line⟩ :: (← scan n false cs)
  | n+1,line,c::cs => do
    let (p,tail) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan n p.after tail)

def lexAll (body : String) : Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) true cs with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported CreateHTML token"

def slot (s : String) := s == "attr" || s == "thisVal"

def declaration : Reader Decl
  | ⟨.word "var",_⟩::⟨.word name,_⟩::ts => do
    guard (slot name)
    let ts ← take [.eq,.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc,
      .word "throw"] ts
    let ⟨.word "new",false⟩::ts := ts | none
    let ts ← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] ts
    return (.throwing name,ts)
  | ts => some (.empty,ts)

def argument : Reader Argument
  | ⟨.str s,_⟩::ts => some (.str s,ts)
  | ⟨.number n,_⟩::ts => some (.number n,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word name,_⟩::ts => if slot name then some (.variableRef name,ts) else none
  | _ => none

def lastArgument : Reader Argument
  | ⟨.rp,_⟩::ts => some (.undef,ts)
  | ts => do
    let (v,ts) ← argument ts
    return (v,← take [.rp] ts)

def call : Reader (Target × String × Argument)
  | ⟨.str s,_⟩::⟨.dot,_⟩::⟨.word f,_⟩::⟨.lp,_⟩::ts => do
    let (v,ts) ← lastArgument ts
    return ((.literal s,f,v),ts)
  | ts => do
    let ts ← take [.word "String",.dot,.word "prototype",.dot] ts
    let ⟨.word f,_⟩::ts := ts | none
    let ts ← take [.dot,.word "call",.lp] ts
    let (r,ts) ← argument ts
    match ts with
    | ⟨.rp,_⟩::more => return ((.explicitThis r,f,.undef),more)
    | ⟨.comma,_⟩::more =>
      let (v,tail) ← argument more
      return ((.explicitThis r,f,v),← take [.rp] tail)
    | _ => none

def expectError : Reader Fault
  | ⟨.word "TypeError",_⟩::ts => some (.type,ts)
  | ⟨.word "Test262Error",_⟩::ts => some (.test,ts)
  | _ => none

def assertion (ts : Tokens) : Option (Assertion × Tokens) := do
  let ts ← take [.word "assert",.dot] ts
  match ts with
  | ⟨.word "sameValue",_⟩::⟨.lp,_⟩::ts =>
    let ((r,f,v),ts) ← call ts
    let ⟨.comma,_⟩::⟨.str s,_⟩::ts := ts | none
    return (⟨r,f,v,.normal s⟩,← take [.rp,.semi] ts)
  | ⟨.word "throws",_⟩::⟨.lp,_⟩::ts =>
    let (e,ts) ← expectError ts
    let ts ← take [.comma,.word "function",.lp,.rp,.lc] ts
    let ((r,f,v),ts) ← call ts
    return (⟨r,f,v,.abrupt e⟩,← take [.semi,.rc,.rp,.semi] ts)
  | _ => none

def assertions : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,more) ← assertion ts
    return a :: (← assertions n more)

def parse (ts : Tokens) : Option Program := do
  let (d,ts) ← declaration ts
  return ⟨d,← assertions ts.length ts⟩

end JsProof.Test262.AnnexHtml
