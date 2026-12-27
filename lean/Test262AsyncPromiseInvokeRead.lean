import Test262AsyncPromiseInvokeSyntax

/-!
Extend the common lexer with the contiguous !== operator and the UTF-8
encoding of U+00A0 (WhiteSpace, never a LineTerminator). A getter and a
data method have different invocation traces. Line boundaries are enforced
at every return, throw and arrow. The counter effects are explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open JsProof.Test262.Runtime (Lexeme)
open AsyncPromiseIter (take noBreak errorValue quoted asciiKey)

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def extra (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '\xc2', '\xa0' :: rest => some (.space line,rest)
  | '!', '=' :: '=' :: rest => some (.symbol (.word "!=="),rest)
  | _,_ => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    if let .symbol (.number _) := part then guard (tail.head? != some '.')
    return (part,tail)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c :: cs => do
    let (part,more) ← extra line c cs
    let tail ← scan n part.after more
    return part.emit line tail

def lexAll (body : String) : Result Tokens :=
  let chars := bytes body
  match scan (chars.length+1) false chars with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Promise override token"


structure Scope where
  dispatch : Invocation := {}
  reference : Option (String × Reason) := none
  promise : Option State := none
  iterator : Option Input := none
  countNext : Bool := false
  countReturn : Bool := false

def comma (ts : Tokens) := (take [.comma] ts).getD ts

def namedError (kind name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word kind,.word name,.eq] ts
  take [.semi] (← errorValue ts)

def newPromise (ts : Tokens) :=
  take [.word "new",.word "Promise",.lp,.word "function",.lp,.rp,.lc,.rc,.rp] ts

def throwRef (name : String) (ts : Tokens) : Option Tokens := do
  let rest ← take [.word "throw"] ts
  take [.word name,.semi] (← noBreak rest)

def throwTest (ts : Tokens) : Option Tokens := do
  let ts ← noBreak (← take [.word "throw"] ts)
  let args ← take [.word "new",.word "Test262Error",.lp] ts
  let rest := match quoted args with | some (_,tail) => tail | none => args
  take [.rp,.semi] rest

def declaration (kind name : String) (ts : Tokens) : Option Tokens :=
  take [.word kind,.word name,.eq] ts

def access (owner key saved : String) : Reader Bool := fun ts => do
  if let some rest := take [.word owner,.dot,.word key,.eq,.word "function",.lp,.rp,.lc] ts then
    let tail ← throwRef saved rest
    return (false,← take [.rc,.semi] tail)
  let rest ← take [.word "Object",.dot,.word "defineProperty",.lp,.word owner,.comma,
    asciiKey key,.comma,.lc] ts
  let accessor := AsyncPromiseIter.Decode.procedure "get" rest
  let start ← match accessor with
    | some body => some body
    | none => take [.word "value",.colon,.word "function",.lp,.rp,.lc] rest
  let tail ← take [.rc] (← throwRef saved start)
  return (accessor.isSome,← take [.rc,.rp,.semi] (comma tail))

def returnExpr (ts : Tokens) : Option Tokens := do noBreak (← take [.word "return"] ts)

def returnHandler : Reader Closing := fun ts => do
  if let some rest := take [.word "get",.word "return",.lp,.rp,.lc] ts then
    return (.getterThrows,← take [.rc] (← throwTest rest))
  let rest ← take [.word "return",.lp,.rp,.lc,.word "returnCount",.addEq,.number 1,.semi] ts
  if let some tail := throwTest rest then return (.throws,← take [.rc] tail)
  if let some tail := returnExpr rest then
    return (.method true,← take [.lc,.rc,.semi,.rc] tail)
  return (.method false,← take [.rc] rest)

def iteratorStep (s : Scope) : Reader Scope := fun ts => do
  let ts ← declaration "let" "iter" ts
  let ts ← take [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] ts
  let ts ← take [.lc,.word "next",.lp,.rp,.lc] (← returnExpr ts)
  let ts ← if s.countNext then take [.word "nextCount",.addEq,.number 1,.semi] ts else some ts
  let ts ← take [.lc] (← returnExpr ts)
  let (payload,ts) ← match s.promise with
    | none => do
      let rest ← take [.word "value",.colon,.word "null",.comma,.word "done",.colon,.word "false"] ts
      pure (Value.null,rest)
    | some status => do
      let rest ← take [.word "done",.colon,.word "false",.comma,.word "value",.colon,.word "promise"] ts
      pure (Value.promise status,rest)
  let (ret,ts) ← returnHandler (← take [.rc,.semi,.rc,.comma] ts)
  let ts ← take [.rc,.semi,.rc,.rc,.semi] ts
  return ({s with iterator := some (.custom payload s.countNext ret)},ts)

def withIterator (s : Scope) : Reader Scope := fun ts => do
  let first := take [.word "let",.word "nextCount",.eq,.number 0,.semi] ts
  if let some tail := take [.word "let",.word "returnCount",.eq,.number 0,.semi] (first.getD ts) then
    return ← iteratorStep {s with countNext := first.isSome,countReturn := true} tail
  guard first.isNone
  return (s,ts)

end JsProof.Test262.AsyncPromiseInvoke
