import Test262ObjectLocaleSyntax

/-!
Preserve restricted line breaks, the captured variable, the property
name, the exact assertion form and the helper's supplied write value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
def locale := [Runtime.Lexeme.word "Object",.dot,.word "prototype",.dot,.word "toLocaleString"]
def holder := [Runtime.Lexeme.word "Boolean",.dot,.word "prototype"]

def slot (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (binding x)
  return (x,t)

def string (ts : Tokens) : Option (Text × Tokens) := do
  let (.string s,t) ← stringKey ts | none
  return (s,t)

def exactText (x : String) (ts : Tokens) : Option Tokens := do
  let (s,t) ← string ts
  guard (decide (s = GeneratorMeta.ascii x))
  return t

def endBody (t : Tokens) := take [.rc] ((take [.semi] t).getD t)

def functionStart := [Runtime.Lexeme.word "function",.lp,.rp,.lc]
def typeofThis := [Runtime.Lexeme.word "typeof",.word "this"]

def patch (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take holder t then
    let t ← take [.dot,.word "toString",.eq] t
    if let some (v,t) := literal t then return (.update (.primitive v),← endStatement t)
    let t ← take [.word "return"] (← take functionStart t)
    sameLine t
    return (.update .method,← endStatement (← endBody (← take typeofThis t)))
  let t ← take holder (← take [.word "Object",.dot,.word "defineProperty",.lp] t)
  let t ← exactText "toString" (← take [.comma] t)
  let t ← take functionStart (← take [.comma,.lc,.word "get",.colon] t)
  let (x,t) ← slot (← take [.word "var"] t)
  let t ← take typeofThis (← take [.eq] t)
  let t ← take [.semi,.word "return"] t
  sameLine t
  let t ← take [.word "return"] (← take functionStart t)
  sameLine t
  let t ← endBody (← endBody (← take [.word x] t))
  return (.update (.getter x),← endStatement (← take [.rc,.rp] t))

def call (t : Tokens) : Option ((Bool × Receiver) × Tokens) := do
  if let some t := take (locale ++ [.dot,.word "call",.lp]) t then
    let (v,t) ← literal t
    guard (decide (v = .undef ∨ v = .primitive .null))
    return ((true,.explicit v),← take [.rp] t)
  let (receiver,t) ← if let some t := take [.word "Object",.dot,.word "prototype"] t then
      pure (Receiver.base,t)
    else if let some t := take [.lc,.rc] t then pure (.blank,t)
    else do
      let (value,t) ← word t
      guard (value == "true" || value == "false")
      pure (.boolean (value == "true"),t)
  let (name,t) ← word (← take [.dot] t)
  guard (name == "toLocaleString" || name == "toString")
  return ((name == "toLocaleString",receiver),← take [.lp,.rp] t)

def expression (t : Tokens) : Option (Expr × Tokens) := do
  if let some ((isLocale,r),t) := call t then return (.call isLocale r,t)
  if let some t := take [.word "typeof"] t then return (.kind,← take locale t)
  if let some t := take locale t then
    if let some t := take [.dot,.word "length"] t then return (.length,t)
    return (.prototype,← take [.dot,.word "prototype"] t)
  if let some (v,t) := literal t then return (.literal v,t)
  let (x,t) ← slot t
  return (.slot x,t)

def condition (t : Tokens) : Option (Command × Tokens) := do
  let t ← take [.lp,.bang] t
  let (positive,t) := match take [.bang] t with
    | some rest => (true,rest)
    | none => (false,t)
  if let some t := take [.word "delete"] t then
    let t ← take [.dot,.word "length"] (← take locale t)
    return (.check positive .remove,← assertionEnd t)
  let (name,t) ← word (← take [.dot] (← take locale t))
  guard (name == "hasOwnProperty" || name == "propertyIsEnumerable")
  let t ← take [.rp] (← exactText "length" (← take [.lp] t))
  return (.check positive (if name == "hasOwnProperty" then .own else .enumerable),← assertionEnd t)

def assertion (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.dot,.word "sameValue",.lp] t then
    let (x,t) ← expression t
    let (y,t) ← expression (← take [.comma] t)
    return (.same x y,← assertionEnd t)
  if let some t := take [.dot,.word "throws",.lp,.word "TypeError",.comma] t then
    let t ← take functionStart t
    guard (take [.lc] t).isNone
    let ((true,r),t) ← call t | none
    return (.throws r,← assertionEnd (← endBody t))
  condition t

def loop (t : Tokens) : Option (Command × Tokens) := do
  let (x,t) ← slot (← take [.lp,.word "var"] t)
  let t ← take locale (← take [.word "in"] t)
  let t ← take [.rp,.lc,.word "assert",.dot,.word "notSameValue",.lp,.word x,.comma] t
  let t ← assertionEnd (← exactText "length" t)
  return (.loop x,← take [.rc] t)

def verify (t : Tokens) : Option (Command × Tokens) := do
  let t ← take locale (← take [.lp] t)
  let t ← exactText "length" (← take [.comma] t)
  let t ← take functionStart (← take [.comma,.word "null",.comma] t)
  let t ← take [.word "return"] t
  sameLine t
  let (s,t) ← string t
  return (.verify s,← endStatement (← take [.rp] (← endBody t)))

def command (t : Tokens) : Option (Command × Tokens) := do
  if let some t := take [.word "var"] t then
    let (x,t) ← slot t
    let t ← take locale (← take [.eq] t)
    return (.save x,← endStatement (← take [.dot,.word "length"] t))
  if let some t := take [.word "assert"] t then return ← assertion t
  if let some t := take [.word "for"] t then return ← loop t
  if let some t := take [.word "verifyNotWritable"] t then return ← verify t
  patch t

def commands : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd :: (← commands n t)
end Read

def parse (t : Tokens) : Option Program := do return ⟨← Read.commands (t.length+1) t⟩
end JsProof.Test262.ObjectLocale
