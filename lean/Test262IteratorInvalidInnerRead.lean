import Test262IteratorInvalidInnerTerms

/-! Bind the captured loop variable independently of the arrow's own
formal. All classes and loop bindings have distinct, safe names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorInvalidInner
open BoundInvocation (Input distinct)
open PrototypeGuards (consume lines)
open IteratorClosure (declareIterator observe)
open JsProof.Test262.Runtime (Tokens)

def decode (ts : Input) : Option Program := do
  let (invalid,t) ← invalidClass ts
  let ((outer,n,f),t) ← IteratorInnerThrow.outer t
  let .word "const" :: .word array :: .eq :: .lb :: t := t | none
  let (v::values,t) ← readArray invalid 12 t | none
  let .word "for" :: .lp :: .word "const" :: .word binder :: t := t | none
  let t ← consume [.word "of",.word array,.rp,.lc] t
  let (it,t) ← declareIterator outer [invalid,array,binder] t
  let .word "const" :: .word mapped :: .eq :: t := t | none
  let (arg,t) ← IteratorLazy.param (← consume [.word it,.dot,.word "flatMap",.lp] t)
  guard (distinct [outer,invalid,array,binder,it,mapped,arg])
  let (before,t) ← observe it (← consume [.word binder,.rp,.semi] t)
  let .word err :: t ← consume [.word "assert",.dot,.word "throws",.lp] t | none
  guard (err == "TypeError" || err == "RangeError")
  let t ← consume [.comma,.lp,.rp,.arrow,.word mapped,.dot,.word "next",.lp,.rp] t
  let (after,[.rc]) ← observe it (← PrototypeGlobals.finish t) | none
  return ⟨⟨n,f,before,err == "TypeError",after⟩,v::values⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorInvalidInner
