import Test262HTMLDDAFromRun
import Test262TypedArraySyntax
import Test262PrototypeGuardsTerms
import Test262PrototypeGlobalsTerms

/-! The helper calls the supplied function once per visit. Its second
argument is never inspected. Bindings in the assertion may only use
the chosen constructor and the outer iterable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFrom
open BoundInvocation (Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def lexAll := BoundInvocation.lexAll

def assertion (source ctor : String) (ts : Input) : Option (Bool × Input) := do
  let .word name :: t ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (name == "TypeError" || name == "RangeError")
  let t ← consume [.comma,.word "function",.lp,.rp,.lc,.word ctor,.dot,.word "from",
    .lp,.word source,.rp,.semi,.rc] t
  return (name == "TypeError", ← PrototypeGlobals.finish t)

def parse (ts : Tokens) : Option Program := do
  let .word "var" :: .word source :: t := ts.map Runtime.Token.lexeme | none
  guard (BoundInvocation.identifier source && !TypedArrayBrands.helperNames.contains source &&
    !["assert","TypeError","RangeError","Symbol","Array","testWithTypedArrayConstructors"].contains source)
  let t ← consume [.eq,.lc,.rc,.semi,.word source,.lb,.word "Symbol",.dot,.word "iterator",.rb,
    .eq,.word "$262",.dot,.word "IsHTMLDDA",.semi] t
  if let .word "testWithTypedArrayConstructors" :: .lp :: .word "function" :: .lp ::
      .word ctor :: .rp :: .lc :: b := t then
    guard ((ctor == "TypedArray" || BoundInvocation.identifier ctor) &&
      ![source,"assert","TypeError","RangeError"].contains ctor)
    let (ok,[.rc,.rp,.semi]) ← assertion source ctor b | none
    return ⟨.typed,ok⟩
  let (ok,[]) ← assertion source "Array" t | none
  return ⟨.array,ok⟩

end JsProof.Test262.HTMLDDAFrom
