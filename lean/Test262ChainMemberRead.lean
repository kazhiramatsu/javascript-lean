import Test262ChainMemberReadValues

/-!
Read both spellings of SuperProperty, all class bodies, instance creation, new.target and constructor assignment. Reject a change of the parent, receiver, method selector or call order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

namespace Read
open ChainCall.Read (beginning endCheck)

def method (s : Heritage.Site) (ts : Tokens) : Option Tokens := do
  let t ← take [.word s.name,.lp,.rp,.lc] ts
  let t ← take [.word "super"] (← AsyncFromSync.start "return" t)
  let t ← take (match s with
    | .computed => [.lb,.str [97],.rb]
    | .absent => [.dot,.word "b"]
    | _ => [.dot,.word "a"]) t
  take [Optional.link,.word s.tail,.semi,.rc] t

def hierarchy (ts : Tokens) : Option Tokens := do
  let t ← take [.word "class",.word "A",.lc,.word "a",.lp,.rp,.lc,.rc] ts
  let t ← take [.rc,.word "class",.word "B",.word "extends",.word "A",.lc]
    (← method .base t)
  let t ← method .absent (← method .computed (← method .dot t))
  take [.rc,.word "const",.word "subcls",.eq,.word "new",.word "B",.lp,.rp,.semi] t

def call (s : Heritage.Site) : Reader Datum := fun ts => do
  let (d,t) ← beginning ts
  let t ← take (match s with
    | .base => [.lp,.word "new",.word "A",.lp,.rp,.rp]
    | _ => [.word "subcls"]) t
  pure (d,← endCheck (← take [.dot,.word s.name,.lp,.rp] t))

def target : Reader Datum := fun ts => do
  let t ← take [.word "class",.word "C",.lc,.word "constructor",.lp,.rp,.lc] ts
  let (d,t) ← beginning t
  let t ← endCheck (← take [.word "new",.dot,.word "target",Optional.link,.word "a"] t)
  pure (d,← take [.rc,.rc,.word "new",.word "C",.lp,.rp,.semi] t)

def last : Reader (Nat × Datum) := fun ts => do
  let t ← take [.word "class",.word "D",.lc,.word "constructor",.lp,.word "val",.rp,.lc,
    .word "this",.dot,.word "a",.eq,.word "val",.semi,.rc,.rc] ts
  let (d,t) ← beginning t
  let (n,t) ← numberToken (← take [.word "new",.word "D",.lp] t)
  pure ((n,d),← endCheck (← take [.rp,Optional.link,.word "a"] t))

def classes : Reader Heritage.Expected := fun ts => do
  let (a,t) ← call .dot (← hierarchy ts)
  let (b,t) ← call .computed t
  let (c,t) ← call .absent t
  let (d,t) ← call .base t
  let (e,t) ← target t
  let ((n,f),t) ← last t
  pure (⟨a,b,c,d,e,n,f⟩,t)

def script : Reader Program := fun ts => do
  let (x,t) ← declaration ts
  let (a,t) ← primitives t
  let (b,t) ← names t
  let (c,t) ← literals t
  let (d,t) ← nested t
  let ((n,e),t) ← templates t
  let (ending,t) ← classes t
  pure (⟨x,n,a ++ b ++ c ++ d ++ e,ending⟩,t)

end Read

end JsProof.Test262.ChainMember
