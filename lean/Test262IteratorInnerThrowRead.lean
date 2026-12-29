import Test262IteratorInnerThrowRun

/-! Closed derived classes and an arrow allocating the inner
iterator. All references to constructors, variables and methods
must resolve to the declarations in the parsed script. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorInnerThrow
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume lines)
open IteratorClosure (observe declareIterator throwBody)

abbrev lexAll := IteratorAdapt.lexAll

def outer : Reader (String × Nat × IteratorClosure.Field)
  | .word "class" :: .word cls :: ts => do
    let t ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.rp,.lc,
      .word "return",.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon] ts
    let .number n :: .rc :: .semi :: .rc :: t := t | none
    let (f,t) ← IteratorLazy.field t
    return ((cls,n,f),t)
  | _ => none

def failure (err : String) : Reader Site
  | .word "return" :: .lc :: .word "done" :: .colon :: .word "false" :: .comma :: ts => do
    let t ← consume [.word "get",.word "value",.lp,.rp,.lc] ts
    return (.value,← consume [.comma,.rc,.semi,.rc,.rc] (← throwBody err t))
  | .word "return" :: .lc :: .word "get" :: .word "done" :: .lp :: .rp :: .lc :: ts => do
    return (.done,← consume [.rc,.semi,.rc,.rc] (← throwBody err ts))
  | ts => do return (.advance,← consume [.rc] (← throwBody err ts))

def classes : Reader (String × String × Site)
  | .word "class" :: .word err :: ts => do
    let .word inner :: ts ← consume [.word "extends",.word "Error",.lc,.rc,.word "class"] ts
      | none
    let t ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.rp,.lc] ts
    let (site,t) ← failure err t
    return ((err,inner,site),t)
  | _ => none

def decode (ts : Input) : Option Program := do
  let ((cls,n,f),ts) ← outer ts
  let ((err,inner,site),ts) ← classes ts
  let (it,.word "const" :: .word mapped :: .eq :: ts) ← declareIterator cls [err,inner] ts
    | none
  guard (distinct [cls,err,inner,it,mapped])
  let (x,t) ← IteratorLazy.param (← consume [.word it,.dot,.word "flatMap",.lp] ts)
  guard (x != inner)
  let t ← consume [.word "new",.word inner,.lp,.rp,.rp,.semi] t
  let (before,t) ← observe it t
  let .word expected :: t ← consume [.word "assert",.dot,.word "throws",.lp] t | none
  guard (expected == err || expected == "TypeError")
  let t ← consume [.comma,.lp,.rp,.arrow,.word mapped,.dot,.word "next",.lp,.rp] t
  let (after,[]) ← observe it (← PrototypeGlobals.finish t) | none
  return ⟨n,f,site,before,expected == err,after⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorInnerThrow
