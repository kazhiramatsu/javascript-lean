import Test262IntlCanonicalSyntax

/-!
Closed callbacks for testWithIntlConstructors. Invocation names,
the undefined versus empty arguments and all subsequent member
reads are consumed in program order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedLists
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take message)
open IntlConstruction.Read (assertion ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

inductive Program where
  | omitted | boxes | matchers (xs : List Text) | elements (xs : List Objects.Value)
  deriving Repr, Lean.ToExpr

namespace Read
def helper : List Lexeme := [.word "testWithIntlConstructors",.lp,.word "function",
  .lp,.word "Constructor",.rp,.lc]
def close : List Lexeme := [.rc,.rp,.semi]
def each (item : String) : List Lexeme := [.dot,.word "forEach",.lp,.word "function",
  .lp,.word item,.rp,.lc]

def invoke (name : String) (args : List Lexeme) : List Lexeme :=
  [.word "var",.word name,.eq,.word "Constructor",.dot,.word "supportedLocalesOf",.lp]
    ++ args ++ [.rp,.semi]

def raises (name : String) : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc]

def size (name : String) : List Lexeme := [.word name,.dot,.word "length"]
def test (name : String) (rhs : List Lexeme) : List Lexeme := assertion ++ size name ++ [.comma] ++ rhs
def empty := invoke "supportedForEmptyList" [.lb,.rb]
def reference := size "supportedForEmptyList"

def omitted (ts : Tokens) : Option Program := do
  let name := "supportedForUndefined"
  let t ← message (← take (invoke name [.word "undefined"] ++ empty ++ test name reference) ts)
  let [] ← take close (← message (← take (test name [.number 0]) t)) | none
  return .omitted

def boxes (ts : Tokens) : Option Program := do
  let t ← message (← take (raises "TypeError" ++ invoke "supportedForNull" [.word "null"] ++ [.rc]) ts)
  let t ← message (← take (empty ++ test "supportedForEmptyList" [.number 0]) t)
  let t ← message (← take (invoke "supportedForNumber" [.number 5] ++
    test "supportedForNumber" reference) t)
  let t ← message (← take (invoke "supportedForBoolean" [.word "true"] ++
    test "supportedForBoolean" reference) t)
  let [] ← take close t | none
  return .boxes

def matcher : List Lexeme :=
  [.lc,.word "localeMatcher",.colon,.word "matcher",.rc]

def format (ts : Tokens) (item : String) : Option Tokens := do
  let ⟨.str _,_⟩::⟨.plus,_⟩::t ← take [.comma] ts | none
  let ⟨.str _,_⟩::t ← take [.word item,.plus] t | none
  take [.rp,.semi] t

def matchers (ts : Tokens) : Option Program := do
  let (xs,t) ← IntlCanonical.Read.array ts
  let t ← take (each "matcher" ++ invoke "supported" ([.lb,.rb,.comma] ++ matcher) ++
    test "supported" [.number 0]) t
  let [] ← take (close ++ close) (← format t "matcher") | none
  return .matchers xs
end Read
end JsProof.Test262.IntlSupportedLists
