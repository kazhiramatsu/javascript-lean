import Test262UsingAccessInput
import Test262UsingScopeRead

/-!
Accept only the specific computed protocol names. Distinguish an async method, a non-async method keyed by @@asyncDispose, and a synchronous method wrapped by GetDisposeMethod. Check all callback receivers and restricted line breaks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := AsyncFromSync.lexAll
namespace Read
open AsyncFromSync (start take tight numberToken textToken booleanToken)
open ResourceStack (Family disposeSymbol)
open ResourceEffect.Parse (symbol)

def beginLiteral := take [.word "var",.word "resource",.eq,.lc]
def endLiteral := take [.rc,.semi]

def written (t : Tokens) : Option Tokens :=
  take [.word "this",.dot,.word "disposed",.eq,.word "true",.semi,.rc] t

def identity (t : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "this",.comma,.word "resource",
    .rp,.semi,.rc] t

def block (a : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let head := take [.word "function",.word "f",.lp,.rp,.lc] t
  guard (!(head.isSome && a))
  let t ← if let some body := head then some body else take [.lc] t
  let t ← if a then start "await" t else some t
  let t ← take [.word "_",.eq,.word "resource",.semi,.rc] (← start "using" t)
  return (head.isSome,← if head.isSome then take [.word "f",.lp,.rp,.semi] t else some t)

def assertion (field : String) (t : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word "resource",.dot,.word field,.comma] t

def assertionEnd (t : Tokens) : Option Tokens := do
  let (_,t) ← textToken (← take [.comma] t)
  take [.rp,.semi] t

def emptyFn (k : Family) (t : Tokens) : Option Tokens := do
  let t ← if k = .async then start "async" t else some t
  take [.word "function",.lp,.rp,.lc,.rc,.semi,.rc] t

def allowed (a : Bool) (k : Family) := a || decide (k = .sync)

def plainHead (a : Bool) (t : Tokens) : Option (Subject × Tokens) := do
  let field := take [.word "disposed",.colon,.word "false",.comma] t
  let getter := take [.word "get"] (field.getD t)
  if let some body := getter then
    guard field.isSome
    let (k,t) ← symbol body
    guard (allowed a k)
    let t ← start "return" (← take [.lc] t)
    let af := start "async" t
    guard (af.isSome = decide (k = .async))
    let t ← written (← take [.word "function",.lp,.rp,.lc] (af.getD t))
    return (.single k af.isSome (.write true),← take [.semi,.rc] t)
  let af := start "async" (field.getD t)
  let (k,t) ← symbol (af.getD (field.getD t))
  guard (allowed a k && (!af.isSome || decide (k = .async)))
  let t ← take [.lc] t
  if !field.isSome then
    return (.single k af.isSome .empty,← take [.rc] t)
  if let some t := identity t then return (.single k af.isSome .identity,t)
  return (.single k af.isSome (.write false),← written t)

def counter (a : Bool) (k : Family) (t : Tokens) : Option (Subject × Tokens) := do
  guard (allowed a k)
  let field := countName k
  let t ← take [.word field,.colon,.number 0,.comma,.word "get"] t
  let (s,t) ← symbol t
  guard (s = k)
  let t ← tight (← take [.lc,.word "this",.dot,.word field] t)
  let t ← start "return" (← take [.increment,.semi] t)
  return (.counted k,← emptyFn k t)

def getterHead (k : Family) (t : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← symbol (← take [.word "get"] t)
  guard (k = s)
  let t ← take [.lc,.word "order",.dot,.word "push",.lp] t
  let (text,t) ← textToken t
  return (text,← start "return" (← take [.rp,.semi] t))

def first (t : Tokens) : Option (Outcome × Tokens) := do
  if let some t := take [.word "null",.semi,.rc] t then return (.nullish false,t)
  if let some t := take [.word "undefined",.semi,.rc] t then return (.nullish true,t)
  return (.method,← emptyFn .async t)

def dual (t : Tokens) : Option (Subject × Tokens) := do
  let (a,t) ← getterHead .async t
  let (answer,t) ← first t
  let (b,t) ← getterHead .sync (← take [.comma] t)
  return (.double answer a b,← emptyFn .sync t)

def logCheck (t : Tokens) : Option (Observation × Tokens) := do
  let t ← take [.word "assert",.dot,.word "deepEqual",.lp,.word "order",.comma,.lb] t
  let (x,t) ← textToken t
  let (xs,t) ← if let some us := take [.comma] t then do
      let (y,v) ← textToken us
      pure ([x,y],v)
    else pure ([x],t)
  return (.order xs,← assertionEnd (← take [.rb] t))

def check (sub : Subject) (t : Tokens) : Option (Observation × Tokens) := do
  match sub with
  | .single _ _ .identity => return (.before,t)
  | .single _ _ .empty => return (.empty,t)
  | .single _ _ (.write _) =>
    let (b,t) ← booleanToken (← assertion "disposed" t)
    return (.changed b,← assertionEnd t)
  | .counted k =>
    let (n,t) ← numberToken (← assertion (countName k) t)
    guard (n < 8)
    return (.times n,← assertionEnd t)
  | .double .. => logCheck t
end Read

def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  let a := head.isSome
  let t := head.getD t
  let l := AsyncFromSync.take [.word "var",.word "order",.eq,.lb,.rb,.semi] t
  let t ← Read.beginLiteral (l.getD t)
  let (sub,t) ← if l.isSome then do
      guard a
      Read.dual t
    else Read.counter a .sync t <|> Read.counter a .async t <|> Read.plainHead a t
  let (func,t) ← Read.block a (← Read.endLiteral t)
  let (test,t) ← Read.check sub t
  let [] ← if a then AsyncFromSync.take [.rc,.rp,.semi] t else some t | none
  return ⟨a,func,sub,test⟩
end JsProof.Test262.UsingAccess
