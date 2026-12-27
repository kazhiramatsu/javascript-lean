import Test262AsyncReturnedSyntax

/-!
The private identifier is one lexical token. Every restricted production checks its line break, including both returns, both async markers, the wrapper receiver and the arrow. No shadowing or source suffix is ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned.Read
open Destructuring.Read (take)

def sameLine (k : Runtime.Lexeme) : Tokens → Option Tokens
  | ⟨actual,false⟩ :: ts => if actual = k then some ts else none
  | _ => none

def terminator (ts : Tokens) : Option Tokens := do
  if let some rest := take [.semi] ts then return rest
  let ⟨.word _,true⟩ :: _ := ts | none
  return ts

def projection (ts : Tokens) : Option (Projection × Tokens) := do
  if let some t := take [.word "x"] ts then return (.parameter,t)
  if let some t := take [.word "new",.dot,.word "target"] ts then return (.newTarget,t)
  return (.sameArguments,← take [.word "a",.same,.word "arguments"] ts)

def inner (ts : Tokens) : Option (Body × Tokens) := do
  let t ← sameLine (.word "async") (← take [.word "return"] ts)
  if let some t := sameLine .lp t then
    let (x,t) ← projection (← sameLine .arrow (← take [.rp] t))
    return (⟨true,x⟩,← take [.semi,.rc] t)
  let t ← take [.lp,.rp,.lc,.word "return"] (← sameLine (.word "function") t)
  let ⟨_,false⟩ :: _ := t | none
  let (x,t) ← projection t
  return (⟨false,x⟩,← take [.semi,.rc,.semi,.rc] t)

def body (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.lp,.word "x",.rp,.lc] ts
  let saved := take [.word "let",.word "a",.eq,.word "arguments",.semi] t
  let (code,rest) ← inner (saved.getD t)
  guard (saved.isSome = (code.projection == .sameArguments))
  return (code,rest)

def methodName (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "async"] ts
  if let some t := sameLine (.word "#method") t then return (true,t)
  return (false,← sameLine (.word "method") t)

def wrapper (static : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if static then take [.word "static"] ts else some ts
  let t ← sameLine (.word "method") (← take [.word "async"] t)
  let t ← sameLine (.word "this") (← take [.lp,.word "x",.rp,.lc,.word "return"] t)
  take [.dot,.word "#method",.lp,.word "x",.rp,.semi,.rc] t

def receiver (static : Bool) (ts : Tokens) : Option (Receiver × Tokens) := do
  let t ← if static then some ts
    else take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] ts
  let t ← take [.word "let",.word "asyncFn",.eq,.word (if static then "C" else "c"),
    .dot,.word "method"] t
  if let some t := take [.semi] t then return (.detached,t)
  let t ← take [.dot,.word "bind",.lp] t
  if let some t := take [.word "C",.rp,.semi] t then return (.ctor,t)
  guard (!static)
  return (.instance,← take [.word "c",.rp,.semi] t)

def klass (ts : Tokens) : Option ((Head × Receiver × Body) × Tokens) := do
  let expr := take [.word "var",.word "C",.eq,.word "class",.lc] ts
  let t ← if let some t := expr then some t else take [.word "class",.word "C",.lc] ts
  let marker := take [.word "static"] t
  let static := marker.isSome
  let (hidden,t) ← methodName (marker.getD t)
  let (code,t) ← body t
  let t ← if hidden then wrapper static t else some t
  let t ← take [.rc] t
  let t ← if expr.isSome then terminator t else some t
  let (bound,t) ← receiver static t
  return ((.klass expr.isSome static hidden,bound,code),t)

def head (ts : Tokens) : Option ((Head × Receiver × Body) × Tokens) := do
  if let some t := take [.word "var",.word "obj",.eq,.lc,.word "async"] ts then
    let (code,t) ← body (← sameLine (.word "method") t)
    let t ← take [.rc,.semi,.word "let",.word "asyncFn",.eq,.word "obj",.dot,.word "method",.semi] t
    return ((.object,.detached,code),t)
  let named := take [.word "var",.word "asyncFn",.eq] ts
  if let some t := take [.word "async"] (named.getD ts) then
    let t ← sameLine (.word "function") t
    let (code,t) ← body (← take [.word "asyncFn"] t)
    if named.isSome then return ((.named,.detached,code),← terminator t)
    return ((.declaration,.detached,code),t)
  klass ts

end JsProof.Test262.AsyncReturned.Read
