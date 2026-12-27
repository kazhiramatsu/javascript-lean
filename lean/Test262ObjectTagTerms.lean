import Test262ObjectTagSyntax

/-!
A complete expression reader for the projected brands, method receiver,
revocation closure and observed tag. A line break in a restricted production
is checked even when the text lies inside a comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
def slot (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (binding x)
  return (x,t)

def string (ts : Tokens) : Option (Text × Tokens) := do
  let (.string s,t) ← stringKey ts | none
  return (s,t)

def endBody (t : Tokens) := take [.rc] ((take [.semi] t).getD t)
def endObject (t : Tokens) := take [.rc] ((take [.comma] t).getD t)

def symbol := [Runtime.Lexeme.word "Symbol",.dot,.word "toStringTag"]
def tagged := [.lb] ++ symbol ++ [.rb]
def intrinsic := [Runtime.Lexeme.word "Object",.dot,.word "prototype",.dot,.word "toString"]

def getter (t : Tokens) : Option (Getter × Tokens) := do
  let t ← take [.word "function",.lp,.rp,.lc] t
  if let some t := take [.word "throw"] t then
    sameLine t
    let t ← take [.word "new",.word "Test262Error",.lp,.rp] t
    return (.fail,← endBody t)
  let t ← take [.word "return"] t
  sameLine t
  if let some t := take [.lc,.rc] t then return (.blank,← endBody t)
  let (text,t) ← string (← take [.word "new",.word "String",.lp] t)
  return (.wrapped text,← endBody (← take [.rp] t))

def functionExpr (t : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.star,.lp,.rp,.lc,.rc] t then return (.function .generator,t)
  let t ← take [.lp,.rp,.lc] t
  if let some t := take [.rc] t then return (.function .ordinary,t)
  let t ← take [.word "return"] t
  sameLine t
  let t ← endBody (← take [.word "arguments"] t)
  return (.arguments,← take [.lp,.rp] t)

def proxy (read : Reader Expr) (revocable : Bool) (t : Tokens) : Option (Expr × Tokens) := do
  let (target,t) ← read t
  let t ← take [.comma,.lc] t
  if let some t := take [.rc,.rp] t then
    return (if revocable then .revocable target none else .proxy target,t)
  guard revocable
  let t ← take [.word "get",.colon,.word "function",.lp,.rp,.lc] t
  let (handle,t) ← slot t
  let t ← endBody (← take [.dot,.word "revoke",.lp,.rp] t)
  return (.revocable target (some handle),← take [.rp] (← endObject t))

def construct (read : Reader Expr) (newTarget : Bool) (t : Tokens) :
    Option (Expr × Tokens) := do
  let (x,t) ← word t
  let n ← native x
  let t ← take [.lp] t
  if let some t := take [.rp] t then return (.build newTarget n none,t)
  let (v,t) ← read t
  return (.build newTarget n (some v),← take [.rp] t)

def atom (read : Reader Expr) (t : Tokens) : Option (Expr × Tokens) := do
  if let some (v,t) := literal t then return (.literal v,t)
  if let some t := take [.word "#regexp"] t then return (.regexp,t)
  if let some t := take [.word "Math"] t then return (.math,t)
  if let some t := take [.word "JSON"] t then return (.json,t)
  if let some t := take symbol t then return (.tagSymbol,t)
  if let some t := take intrinsic t then return (.intrinsic,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] t then
    let (v,t) ← read t
    return (.ownParent v,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp,.lc,.rc,.comma] t then
    let t ← take [.comma,.lc,.word "get",.colon] (← take symbol t)
    let (.fail,t) ← getter t | none
    return (.poisoned,← take [.rp] (← endObject t))
  if let some (name,rest) := word t then
    if let some n := native name then
      if let some rest := take [.dot,.word "prototype"] rest then return (.prototype n,rest)
      return ← construct read false t
  if let some t := take [.word "new"] t then
    if let some t := take [.word "Proxy",.lp] t then return ← proxy read false t
    return ← construct read true t
  if let some t := take [.word "Proxy",.dot,.word "revocable",.lp] t then
    return ← proxy read true t
  if let some t := take [.word "async"] t then
    sameLine t
    return (.function .asyncFn,← take [.word "function",.lp,.rp,.lc,.rc] t)
  if let some t := take [.word "function"] t then return ← functionExpr t
  if let some t := take [.lp,.word "function"] t then
    let (.arguments,t) ← functionExpr t | none
    return (.arguments,← take [.rp] t)
  if let some t := take [.lb,.rb] t then return (.emptyArray,t)
  if let some t := take [.lc] t then
    if let some t := take [.rc] t then return (.blank,t)
    let t ← take [.word "toString",.colon,.word "function",.lp,.rp,.lc,.word "return"] t
    sameLine t
    let (s,t) ← string t
    return (.withMethod s,← endObject (← endBody t))
  let (x,t) ← slot t
  if let some t := take [.lp,.rp] t then return (.generator x,t)
  return (.slot x,t)

def suffixes : Nat → Expr → Reader Expr
  | 0,_,_ => none
  | n+1,v,t => do
    if let some t := take [.dot,.word "constructor"] t then
      return ← suffixes n (.field v .constructor) t
    if let some t := take [.dot,.word "prototype"] t then
      return ← suffixes n (.field v .prototype) t
    if let some t := take [.dot,.word "proxy"] t then
      return ← suffixes n (.field v .proxy) t
    if let some t := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp] t then
      return ← suffixes n (.iterator v) t
    return (v,t)

def expression : Nat → Reader Expr
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.lp,.rp] t then
      sameLine t
      return (.function .arrow,← take [.arrow,.lc,.rc] t)
    if let some t := take [.word "_"] t then
      sameLine t
      let (s,t) ← string (← take [.arrow] t)
      return (.function (.parameter s),t)
    let (v,t) ← atom (expression n) t
    suffixes 5 v t

def expr := expression 9

end Read
end JsProof.Test262.ObjectTag
