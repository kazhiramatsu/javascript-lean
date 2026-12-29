import Test262IteratorZipOpenSyntax
import Test262IteratorZipScript
import Test262PropertyNaNScan

/-!
Shared source restrictions. A single deferred getter marks a return
accessor. Subject names and assertions for their receivers must agree.
The equality token of the proxy handler is maximal-munch ===.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := IteratorZip.Tokens
def lexAll := PropertyNaN.lexAll
namespace Read
open KeyedTable.Read (take datum label word Reader)
open IteratorStream.Read (list)
open IteratorZip.Read (same endCheck func decl thrown body nonLine endObj natural initLog
  failure raises returned logged staticMethod push closePush reset string)

def endLiteral (t : Tokens) := do take [.semi] (← endObj t)
def loop (t : Tokens) := take [.word "for",.lp,.word "var"] t
def begin (name : String) (t : Tokens) := do take [.lc] (← decl name t)
def emptyClass := take [.word "class",.word "ExpectedError",.word "extends",.word "Error",.lc,.rc]
def expect (t : Tokens) := do
  let (.raises .expected,t) ← raises true t | none
  take [.rc] t

def returnThis (t : Tokens) := do
  take [.word "this",.semi,.rc] (← nonLine (← take [.word "return"] t))
def iterator := take [.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc]
def getter (name : String) (t : Tokens) := do body name (← take [.word "get"] t)
def expected (err : String) (t : Tokens) := do
  staticMethod (← func (← take [.word err,.comma] (← thrown t)))

def message : Reader Text := fun t => do
  let (s,t) ← string (← push t)
  return (s,← closePush t)

def trace : Reader (List Text) := fun t => do
  let (.trace xs,t) ← IteratorZip.Read.assertLog t | none
  return (xs,t)

def finalTrace (t : Tokens) := do
  let t ← endCheck (← take [.rp,.semi,.rc] t)
  trace t

def check (err : String) : Reader (Bool × List Text) := fun t => do
  let (keyed,t) ← expected err t
  let (xs,t) ← finalTrace (← take [.word "iterables"] t)
  return ((keyed,xs),t)

def subject (x : String) : Reader Subject := fun t => do
  let (n,t) ← logged true x "next" (← begin x t)
  let t ← take [.comma] t
  let got := take [.word "get"] t
  let (c,t) ← logged true x "return" (got.getD t)
  return (⟨x,n,c,got.isSome⟩,← endLiteral t)

def firstTwo : Reader (List Subject) := fun t => do
  let (a,t) ← subject "first" (← initLog t)
  let (b,t) ← subject "second" t
  return ([a,b],t)

def answerClose : Reader Text := fun t => do
  let (msg,t) ← message (← body "return" (← take [.comma] t))
  let (.raises .test,t) ← raises true t | none
  return (msg,← endLiteral (← take [.rc] t))

def fromArray (extra : Bool) : Reader (Text × Text) := fun t => do
  let t ← take [.lb,.word "first",.comma,.word "second"] (← decl "elements" t)
  let t ← if extra then take [.comma,.word "badIterator"] t else some t
  let t ← decl "elementsIter" (← take [.rb,.semi] t)
  let t ← take [.word "elements",.dot,.word "values",.lp,.rp,.semi] t
  let t ← returnThis (← iterator (← begin "iterables" t))
  let t ← body "next" (← take [.comma] t)
  let (advance,t) ← message t
  let t ← if extra then nonLine (← take [.word "return"] t) else decl "result" t
  let t ← take [.word "elementsIter",.dot,.word "next",.lp,.rp,.semi] t
  let t ← if extra then some t else do
    let t ← expect (← take [.word "if",.lp,.word "result",.dot,.word "done",.rp,.lc] t)
    take [.word "result",.semi] (← nonLine (← take [.word "return"] t))
  let (finish,t) ← answerClose (← take [.rc] t)
  return ((advance,finish),t)

def outerStep (subjects : List Subject) (t : Tokens) : Option Program := do
  let ((advance,finish),t) ← fromArray false t
  let ((false,log),[]) ← check "ExpectedError" t | none
  return ⟨subjects,[⟨.outer advance finish none,some .expected,log⟩]⟩

def property (subjects : List Subject) (t : Tokens) : Option Program := do
  let (sym,t) ← subject "symbol" t
  let (index,t) ← subject "arrayIndex" t
  let t ← begin "iterables" t
  let t ← take [.lb,.word "Symbol",.lp,.rp,.rb,.colon,.word "symbol",.comma,
    .word "first",.comma,.word "second",.comma] t
  let t ← expect (← getter "third" t)
  let (n,t) ← natural (← take [.comma] t)
  let t ← endLiteral (← take [.colon,.word "arrayIndex"] t)
  let ((true,log),[]) ← check "ExpectedError" t | none
  return ⟨subjects ++ [sym,index],[⟨.property n,some .expected,log⟩]⟩

def proxy (subjects : List Subject) (t : Tokens) : Option Program := do
  let t ← take [.word "new",.word "Proxy",.lp,.lc,.word "first",.comma,.word "second",.comma,
    .word "third",.colon,.word "null",.rc,.comma,.lc] (← decl "iterables" t)
  let t ← take [.word "getOwnPropertyDescriptor",.lp,.word "target",.comma,.word "propertyKey",.rp,.lc] t
  let (name,t) ← string (← take [.word "if",.lp,.word "propertyKey",.word "==="] t)
  let t ← expect (← take [.rp,.lc] t)
  let t ← nonLine (← take [.word "return"] t)
  let t ← take [.word "Reflect",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "target",.comma,.word "propertyKey",.rp,.semi,.rc] t
  let t ← take [.rp,.semi] (← endObj t)
  let ((true,log),[]) ← check "ExpectedError" t | none
  return ⟨subjects,[⟨.descriptor name,some .expected,log⟩]⟩

def openFailure (t : Tokens) : Option Program := do
  let (subjects,t) ← firstTwo (← emptyClass t)
  outerStep subjects t <|> property subjects t <|> proxy subjects t
end Read
end JsProof.Test262.IteratorZipOpen
