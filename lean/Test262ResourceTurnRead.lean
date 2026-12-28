import Test262ResourceConstructRun
import Test262ResourceQueue

/-! The two outer then-chains and the expected labels come from
the Script. Changing either the number of jobs or the asserted order
changes the proposition checked by the kernel. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceTurn
open Objects ResourceStack
open GeneratorMeta (V key ascii num flag str)
open Values (Text)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

inductive Use where
  | absent | undef | nullish
  deriving Repr, DecidableEq, Lean.ToExpr

structure Lane where
  delayed : Bool
  label : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | alone (use : Use)
  | order (use : Use) (left : Lane) (middle : Text) (right : Lane) (expected : List Text)
  | marker (before immediately after : Bool)
  | repeatClose
  deriving Repr, Lean.ToExpr

namespace Parse
open JsProof.Test262.Runtime (Lexeme)
open ProtoRealm.Read (take word)
open ProxyCall.Read (assertionEnd)

def stack : List Lexeme := [.word "var",.word "stack",.eq,.word "new",
  .word "AsyncDisposableStack",.lp,.rp,.semi]

def call : List Lexeme := [.word "stack",.dot,.word "disposeAsync",.lp,.rp]

def use (ts : Tokens) : Option (Use × Tokens) := do
  let some t := take [.word "stack",.dot,.word "use",.lp] ts | return (.absent,ts)
  let (v,t) ← word t
  let t ← take [.rp,.semi] t
  if v = "null" then return (.nullish,t)
  if v = "undefined" then return (.undef,t)
  none

def arrow (ts : Tokens) := do
  let t ← take [.dot,.word "then",.lp,.lp,.rp] ts
  ProxyOrigin.Read.sameLine t
  take [.arrow] t

def push (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str msg,_⟩ :: t ← take [.lc,.word "sequence",.dot,.word "push",.lp] (← arrow ts) | none
  return (msg,← take [.rp,.semi,.rc,.rp] t)

def lane (ts : Tokens) : Option (Lane × Tokens) := do
  let t ← take [.word "Promise",.dot,.word "resolve",.lp,.rp] ts
  let delayed := (arrow t).bind (take [.number 0,.rp])
  let (label,rest) ← push (delayed.getD t)
  return (⟨delayed.isSome,label⟩,rest)

def order (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "sequence",.eq,.lb,.rb,.semi] ts
  let (u,t) ← use t
  let (left,t) ← lane (← take [.word "await",.word "Promise",.dot,.word "all",.lp,.lb] t)
  let (middle,t) ← push (← take (.comma :: call) t)
  let (right,t) ← lane (← take [.comma] t)
  let t ← take [.rb,.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "sequence",.comma,.lb] t
  let ⟨.str a,_⟩ :: ⟨.comma,_⟩ :: ⟨.str b,_⟩ :: ⟨.comma,_⟩ :: ⟨.str c,_⟩ :: t := t | none
  return (.order u left middle right [a,b,c],← assertionEnd (← take [.rb] t))

def save (s : String) : List Lexeme :=
  [.word "var",.word s,.eq,.word "stack",.dot,.word "disposed",.semi]

def same (name : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma]

def boolean (s : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← word (← take (same s) ts)
  guard (b = "true" ∨ b = "false")
  return (b == "true",← assertionEnd t)

def marker (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take (save "wasDisposed" ++ [.word "var",.word "p",.eq] ++ call ++ [.semi] ++
    save "wasDisposedBeforeAwait" ++ [.word "await",.word "p",.semi] ++
    save "isDisposedAfterAwait") ts
  let (a,t) ← boolean "wasDisposed" t
  let (b,t) ← boolean "wasDisposedBeforeAwait" t
  let (c,t) ← boolean "isDisposedAfterAwait" t
  return (.marker a b c,t)

def repeatClose (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take ([.word "var",.word "p",.eq] ++ call ++ [.semi,.word "var",.word "r1",.eq,
    .word "await"] ++ call ++ [.semi,.word "var",.word "r2",.eq,.word "await",.word "p",
    .semi,.word "var",.word "r3",.eq,.word "await"] ++ call ++ [.semi]) ts
  let t ← ["r1","r2","r3"].foldlM (fun t x => do
    assertionEnd (← take (same x ++ [.word "undefined"]) t)) t
  return (.repeatClose,t)

def alone (ts : Tokens) : Option (Program × Tokens) := do
  let (u,t) ← use ts
  return (.alone u,← take ([.word "await"] ++ call ++ [.semi]) t)

def wrapper (ts : Tokens) : Option Tokens := do
  let t ← take [.word "asyncTest",.lp,.word "async"] ts
  ProxyOrigin.Read.sameLine t
  take [.word "function",.lp,.rp,.lc] t

end Parse

def parse (ts : Tokens) : Option Program := do
  let t ← ProtoRealm.Read.take Parse.stack (← Parse.wrapper ts)
  let (p,t) ← Parse.order t <|> Parse.marker t <|> Parse.repeatClose t <|> Parse.alone t
  guard (← ProtoRealm.Read.take [.rc,.rp,.semi] t).isEmpty
  return p

end JsProof.Test262.ResourceTurn
