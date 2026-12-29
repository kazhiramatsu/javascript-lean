import Test262IteratorMethodChainRun

/-! The result binding must refer to the chain's second request.
Preserve the supplied value and default expression independently.
Each loop variable must occur in the correct application position. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorMethodChain
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct scalar)
open PrototypeGuards (consume bool lines)
open IteratorResultCopy (expect)

abbrev lexAll := IteratorAdapt.lexAll

def body : Reader (String × Values.Datum × Nat)
  | .word "class" :: .word cls :: t => do
    let t ← consume [.word "extends",.word "Iterator",.lc,.word "next",.lp,.word "value",.eq] t
    let (v,.rp :: .lc :: t) ← scalar t | none
    let .number n :: .rp :: .semi :: t ← expect "arguments" "length" t | none
    let t ← consume [.word "return",.lc,.word "done",.colon,.word "false",.comma,.word "value",
      .rc,.semi,.rc,.rc] t
    return ((cls,v,n),t)
  | _ => none

def decode (ts : Input) : Option Program := do
  let ((cls,v,n),t) ← body ts
  let ((name,qs),t) ← IteratorLazy.declaration [cls] t
  let (a,t) ← IteratorLazy.outer [cls] name t
  let (b,.word "const" :: .word i :: .eq :: t) ← IteratorLazy.outer [a,cls] name t | none
  let .word "const" :: .word j :: .eq :: t ← consume [.word "new",.word cls,.lp,.rp,.semi] t
    | none
  let t ← consume [.word a,.lp,.word b,.lp,.word i,.rp,.rp,.semi] t
  let .word "let" :: .word r :: .eq :: t ← consume [.word j,.dot,.word "next",.lp,.rp,.semi] t
    | none
  guard (qs.length ≤ 5 && distinct [cls,name,a,b,i,j,r])
  let (supplied,.rp :: .semi :: t) ← scalar (← consume [.word j,.dot,.word "next",.lp] t) | none
  let .word d :: .rp :: .semi :: t ← expect r "done" t | none
  let (wanted,[.rp,.semi,.rc,.rc]) ← scalar (← expect r "value" t) | none
  return ⟨v,n,qs,supplied,← bool d,wanted⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (lines ts && IteratorInputs.arrows ts) = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorMethodChain
