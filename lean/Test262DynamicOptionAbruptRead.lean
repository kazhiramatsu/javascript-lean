import Test262DynamicOptionInterrupt
import Test262DynamicOptionErrors

/-!
Consume the callback or generator body, its invocation and the trailing counter checks. The second argument must be the indicated function call or the suspended yield. No additional statements, duplicate variable names or alternate assertion operands are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Abrupt
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take name sameLine)
open Interrupt (Driver)

structure Subject where
  counter : String
  later : String
  text : Text
  driver : Driver
  observed : Option Nat
  before : Nat
  after : Nat
  deriving Repr

def intro (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "var"] ts)
  return (x,← take [.eq,.number 0,.semi] t)

def same (path : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ⟨.number n,_⟩ :: tail ← take (path ++ [.comma]) t | none
  return (n,← take [.rp,.semi] tail)

def operand (counter later : String) (rhs : List Lexeme) (ts : Tokens) :
    Option (Text × Tokens) := do
  let ⟨.str text,_⟩ :: t ← take [.word counter,.addEq,.number 1,.comma,.word "import",.lp] ts | none
  let t ← take (.comma :: rhs ++ [.rp,.comma,.word later,.addEq,.number 1,.semi]) t
  return (text,t)

def finish (x y : String) (text : Text) (driver : Driver) (expected : Option Nat)
    (ts : Tokens) : Option Subject := do
  let (a,t) ← same [.word x] ts
  let (b,[]) ← same [.word y] t | none
  return ⟨x,y,text,driver,expected,a,b⟩

def raises (x y : String) (ts : Tokens) : Option Subject := do
  let (f,t) ← name (← take [.word "function"] ts)
  guard (Modules.distinct [x,y,f])
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc] t
  let (text,t) ← operand x y [.word f,.lp,.rp] t
  finish x y text .throwCall none (← take [.rc,.rp,.semi] t)

def closes (x y : String) (ts : Tokens) : Option Subject := do
  let (it,t) ← name (← take [.word "var"] ts)
  let t ← take [.eq,.word "function",.star,.lp,.rp,.lc] t
  let (text,t) ← operand x y [.word "yield"] t
  let t ← take [.rc,.lp,.rp,.semi,.word it,.dot,.word "next",.lp,.rp,.semi] t
  let (r,t) ← name (← take [.word "var"] t)
  guard (Modules.distinct [x,y,it,r])
  let ⟨.number n,_⟩ :: t ← take [.eq,.word it,.dot,.word "return",.lp] t | none
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word r,
    .dot,.word "done",.comma,.word "true",.rp,.semi] t
  let (expected,t) ← same [.word r,.dot,.word "value"] t
  finish x y text (.closing n) (some expected) t

def parse (ts : Tokens) : Option Subject := do
  let (x,t) ← intro ts
  let (y,t) ← intro t
  raises x y t <|> closes x y t

def readSource (strict : Bool) (source : String) : Option Subject := do
  parse (← Runtime.tokenize strict source)

theorem decoded {strict source p} (h : readSource strict source = some p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse ts = some p := by
  obtain ⟨ts,read,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Runtime.tokenize_sound read,ok⟩

end JsProof.Test262.DynamicOption.Abrupt
