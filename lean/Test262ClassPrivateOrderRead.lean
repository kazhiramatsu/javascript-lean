import Test262ClassPrivateOrderSyntax

/-!
A closed method with an explicit unbranded receiver, or a derived
constructor that evaluates this before super. The expected exception or
post-write value is parsed separately from the method body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assignment (Actions Executes)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)

def field := take [.word "#",.word "field",.semi]
def left := take [.word "this",.dot,.word "#",.word "field"]
def call := take [.word "C",.dot,.word "prototype",.dot,.word "m",.dot,.word "call",
    .lp,.lc,.rc,.rp,.semi]

def getter := take [.word "var",.word "object",.eq,.lc,.word "get",.word "a",.lp,.rp,.lc]

def assign (t : Tokens) : Option Tokens := do
  let t ← left (← take [.rc,.rc,.semi,.lp,.lc,.word "a",.colon] t)
  take [.rc,.eq,.word "object",.rp,.semi] t

def arrow (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "init",.eq,.lp,.rp] t
  sameLine t
  take [.arrow] t

def expected (t : Tokens) : Option (Expected × Tokens) := do
  let (x,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let kind ← match x with
    | "ReferenceError" => some Expected.reference
    | "Test262Error" => some Expected.harness
    | "TypeError" => some Expected.type
    | _ => none
  return (kind,← take [.comma,.word "function",.lp,.rp,.lc] t)

def caught (ctor : Bool) (t : Tokens) : Option Expected := do
  let (e,t) ← expected (← take [.rc,.rc] t)
  let t ← if ctor then take [.word "new",.word "C",.lp,.rp,.semi] t else call t
  let [] ← assertionEnd (← take [.rc] t) | none
  return e

def early (t : Tokens) : Option Program := do
  let t ← field (← take [.word "class",.word "C",.word "extends",.word "class",.lc,.rc,.lc] t)
  let t ← arrow (← take [.word "constructor",.lp,.rp,.lc] t)
  let t ← getter (← take [.word "super",.lp,.rp,.semi] t)
  let t ← assign (← take [.word "init",.lp,.rp,.semi] t)
  return ⟨.early,← caught true t⟩

def action := take [.word "m",.lp,.rp,.lc]

def stamp (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "Base",.lc,.word "constructor",.lp,.word "o",.rp,
    .lc,.word "return"] t
  sameLine t
  let t ← field (← take [.word "o",.semi,.rc,.rc,.word "class",.word "C",.word "extends",
    .word "Base",.lc] t)
  let t ← arrow (← action t)
  let t ← getter (← take [.word "new",.word "C",.lp,.word "this",.rp,.semi] t)
  let t ← take [.word "init",.lp,.rp,.semi,.word "return"] t
  sameLine t
  let (.string v,t) ← stringKey t | none
  let t ← assign (← take [.semi] t)
  let t ← left (← same t)
  let (.string w,t) ← stringKey (← take [.comma] t) | none
  let [] ← call (← take [.rc,.rc] (← assertionEnd t)) | none
  return ⟨.stamp v,.stored w⟩

def poison (t : Tokens) : Option (Subject × Tokens) := do
  let t ← take [.word "throw"] (← getter t)
  sameLine t
  let t ← assign (← take [.word "new",.word "Test262Error",.lp,.rp,.semi] t)
  return (.poison,t)

def single (array loop : Bool) (t : Tokens) : Option (Subject × Tokens) := do
  let (n,t) ← natural (← take (if array then [.lb] else [.lc,.word "a",.colon]) t)
  let t ← take (if array then [.rb] else [.rc]) t
  let t ← if loop || !array then take [.rp] t else some t
  let mode := if array then
      (if loop then Pattern.iterate else .element)
    else (if loop then Pattern.enumerate else .property)
  return (.single mode n,← take [.semi] t)

def loop (t : Tokens) : Option (Subject × Tokens) := do
  let t ← left (← take [.word "for",.lp] t)
  if let some t := take [.word "of"] t then return ← single true true t
  single false true (← take [.word "in"] t)

def pattern (t : Tokens) : Option (Subject × Tokens) := do
  let array := take [.lb] t
  let t ← if let some t := array then some t else take [.lp,.lc] t
  let rest := take [.word "..."] t
  let t ← if let some t := rest then some t else
    if array.isSome then some t else take [.word "a",.colon] t
  let t ← take (if array.isSome then [.rb,.eq] else [.rc,.eq]) (← left t)
  if rest.isSome then
    let t ← take (if array.isSome then [.lb,.rb,.semi] else [.lc,.rc,.rp,.semi]) t
    return (.rest array.isSome,t)
  single array.isSome false t

def method (t : Tokens) : Option Program := do
  let t ← action (← field (← take [.word "class",.word "C",.lc] t))
  let (subject,t) ← poison t <|> loop t <|> pattern t
  return ⟨subject,← caught false t⟩
end Read

def parse (t : Tokens) := Read.early t <|> Read.stamp t <|> Read.method t
end JsProof.Test262.ClassPrivateOrder
