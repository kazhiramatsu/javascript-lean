import Test262JSONNamespaceRun

/-! Require a single alias initialized from JSON. Every call is zero-arity.
The optional local result cannot shadow a callee or any harness name.
A postfix increment must have no intervening LineTerminator. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.JSONNamespace
open BoundInvocation (Input)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := NumberRange.lexAll

def base (aliasName s : String) := s == "JSON" || s == aliasName

def invoke (aliasName : String) (ts : Input) : Option Program := do
  let .word kind :: ts ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  let want ← match kind with
    | "TypeError" => some ErrorKind.typeError
    | "RangeError" => some ErrorKind.rangeError
    | _ => none
  let ts ← consume [.comma,.word "function",.lp,.rp,.lc] ts
  let ts ← match ts with
    | .word "var" :: .word name :: .eq :: rest => do
      guard (BoundInvocation.distinct [name,aliasName])
      pure rest
    | rest => some rest
  let (m,ts) := match ts with
    | .word "new" :: rest => (Invocation.construct,rest)
    | rest => (Invocation.call,rest)
  let .word target :: ts := ts | none
  guard (base aliasName target)
  let ts ← consume [.lp,.rp,.semi,.rc] ts
  guard (← finish ts).isEmpty
  return .rejects m want

def loop (aliasName : String) (ts : Input) : Option Program := do
  let .word "var" :: .word i :: ts := ts | none
  let .word p :: .word "in" :: .word target :: ts ←
    consume [.eq,.number 0,.semi,.word "for",.lp,.word "var"] ts | none
  guard (BoundInvocation.distinct [aliasName,i,p] && base aliasName target)
  let ts ← consume [.rp,.lc,.word i,.increment,.semi,.rc] ts
  let .number n :: ts ← consume [.word "assert",.dot,.word "sameValue",.lp,.word i,.comma] ts | none
  guard (← finish ts).isEmpty
  return .count n

def parse (tokens : Runtime.Tokens) : Option Program := do
  guard (tokens.all fun t => !(t.line && decide (t.lexeme = .increment)))
  let .word "var" :: .word aliasName :: .eq :: .word "JSON" :: .semi :: ts :=
    NumberRange.separated tokens | none
  guard (BoundInvocation.identifier aliasName)
  match ts with
  | .word "var" :: _ => loop aliasName ts
  | _ => invoke aliasName ts

end JsProof.Test262.JSONNamespace
