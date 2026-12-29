import Test262ErrorSequenceOrder
import Test262GlobalPrimitiveRead

/-!
Read the proxy target and trap, property condition, alternate branch, both accessor bodies and thrown values. All return and throw operands must respect line boundaries. Compare the actual sequence pushes to the independent assertion values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string message)

def lex (s : String) : Result Tokens :=
  let input := bytes s
  match Runtime.Lex.scan false (input.length+1) false input with
  | none => reject "error-sequence" "unsupported token"
  | some ts => .ok ts

inductive Program where
  | options (s : Labels)
  | ordered (s : Labels) (want : List Text)
  | symbols (a b : Bool)
  | hooks (s : Labels) (a b c : Bool)
  deriving Lean.ToExpr

def letMessage (ts : Tokens) :=
  take [.word "var",.word "message",.eq] ts

def abrupt (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.word "new",false⟩::tail ← take [.word "throw"] ts | none
  let (s,t) ← string (← take [.word "Test262Error",.lp] tail)
  return (s,← take [.rp,.semi] t)

def failed (ts : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "new",.word "Error",.lp,.word "message",.comma,
    .word "options",.rp,.semi,.rc] ts
  message t

def options (m : Text) (ts : Tokens) : Option Program := do
  let (a,t) ← abrupt (← take [.word "var",.word "options",.semi,.word "options",.eq,
    .word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "has",.lp,.word "target",
    .comma,.word "prop",.rp,.lc,.word "if",.lp,.word "prop",.same,.str (ascii "cause"),.rp,.lc] ts)
  let ⟨.word "prop",false⟩::u ← take [.rc,.word "return"] t | none
  let v ← failed (← take [.word "in",.word "target",.semi,.rc,.comma,.rc,.rp,.semi] u)
  let (b,w) ← abrupt (← take [.word "options",.eq,.lc,.word "get",.word "cause",.lp,.rp,.lc] v)
  let [] ← failed (← take [.rc,.comma,.rc,.semi] w) | none
  return .options ⟨m,[],a,b⟩

def push (x : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (label,t) ← string (← take [.word "sequence",.dot,.word "push",.lp] ts)
  let ⟨.word actual,false⟩::rest ← take [.rp,.semi,.word "return"] t | none
  guard (actual = x)
  return (label,← take [.semi,.rc,.comma,.rc,.comma] rest)

def sequence (m : Text) (ts : Tokens) : Option Program := do
  let (c,t) ← string (← take [.word "var",.word "cause",.eq,.lc,.word "message",.colon] ts)
  let (a,u) ← push "message" (← take [.rc,.semi,.word "var",.word "sequence",.eq,.lb,.rb,.semi,
    .word "new",.word "Error",.lp,.lc,.word "toString",.lp,.rp,.lc] t)
  let (b,v) ← push "cause" (← take [.lc,.word "get",.word "cause",.lp,.rp,.lc] u)
  let (x,w) ← string (← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "sequence",.comma,.lb] v)
  let (y,r) ← string (← take [.comma] w)
  let [] ← message (← take [.rb] r) | none
  return .ordered ⟨m,c,a,b⟩ [x,y]

def ordinary (ts : Tokens) : Option Program := do
  let (m,rest) ← string (← letMessage ts)
  let more ← take [.semi] rest
  match more with
  | ⟨.word "var",_⟩::⟨.word "options",_⟩::_ => options m more
  | _ => sequence m more

end JsProof.Test262.ErrorSequence
