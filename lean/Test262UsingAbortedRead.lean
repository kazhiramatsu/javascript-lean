import Test262UsingAbortedLex
import Test262UsingAbortedInput
import Test262UsingAccessRead

/-!
Check the unexecuted loop test, increment and body too. Both forms require two bindings in a single lexical declaration and a direct call of getResource in its second initializer. Disallow restricted line breaks, including those hidden in a comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAborted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open AsyncFromSync (take start tight booleanToken textToken)

namespace Read
def prefixLoop (t : Tokens) :=
  take [.word "var",.word "i",.eq,.number 0,.semi,.word "for",.lp] t

def suffixLoop (t : Tokens) : Option Tokens := do
  let t ← take [.word "i",.word "<",.number 1,.semi,.word "i"] t
  take [.increment,.rp,.lc,.rc] (← tight t)

def declaration (a : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let head := prefixLoop t
  let t := head.getD t
  let t ← if a then start "await" t else some t
  let t ← take [.word "_1",.eq,.word "resource",.comma,.word "_2",.eq,.word "getResource",
    .lp,.rp,.semi] (← start "using" t)
  return (head.isSome,← if head.isSome then suffixLoop t else some t)

def assertion (a : Bool) (t : Tokens) : Option (Bool × Tokens) := do
  let t ← if a then take [.word "await"] t else some t
  let method := if a then "throwsAsync" else "throws"
  let t ← take [.word "assert",.dot,.word method,.lp,.word "Error",.comma] t
  let t ← if a then UsingScope.Read.asyncFunction t else take [.word "function",.lp,.rp,.lc] t
  let (loop,t) ← declaration a t
  let t ← take [.rc] t
  let t ← if loop then take [.comma,.str (GeneratorMeta.ascii "for")] t else some t
  return (loop,← take [.rp,.semi] t)

def resource (a : Bool) (t : Tokens) : Option (ResourceStack.Family × Tokens) := do
  let t ← UsingAccess.Read.beginLiteral t
  let (sub,t) ← UsingAccess.Read.plainHead a t
  let .single k direct (.write false) := sub | none
  guard (direct = decide (k = .async))
  return (k,← UsingAccess.Read.endLiteral t)

def getter (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "getResource",.lp,.rp,.lc] t
  take [.word "new",.word "Error",.lp,.rp,.semi,.rc] (← start "throw" t)
end Read

def parse (t : Tokens) : Option Program := do
  let head := UsingScope.Read.asyncHead t
  let a := head.isSome
  let (k,t) ← Read.resource a (head.getD t)
  let (loop,t) ← Read.assertion a (← Read.getter t)
  let (expected,t) ← booleanToken (← UsingAccess.Read.assertion "disposed" t)
  let t ← UsingAccess.Read.assertionEnd t
  let t ← if a then take [.rc,.rp,.semi] t else some t
  guard t.isEmpty
  return ⟨a,k,loop,expected⟩
end JsProof.Test262.UsingAborted
