import Test262ChainKeyRead

/-!
The closure declaration follows two successful reads. A line break before the arrow is disallowed. Automatic semicolon insertion must end the const declaration. All other delimiters are checked explicitly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainKey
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
open ChainFlow (State World fetch put fresh record initial keyOf data writeNew Ops Link run Runs run_iff)

namespace Read
open ChainFlow.Read (beginConst head)

def answer : Reader Datum := fun ts => do
  let (v,t) ← ValueChoice.Read.data (← head ts)
  pure (v,← take [.comma] t)

def finish (e : Datum) (x : String) (ls : List Part) : Reader Operation := fun t => do
  pure (.test ⟨x,ls,e,none⟩,← take [.rp,.semi] t)

def offset (nested : Bool) : Reader Operation := fun ts => do
  let (v,t) ← answer ts
  let base := if nested then "obj" else "arr"
  let t ← take [.word base,Optional.link] t
  let t ← take (if nested then [.word "arr"] else []) t
  let (n,t) ← numberToken (← take [.lb,.word "i",.plus] t)
  let ls := if nested then [field true "arr"] else []
  finish v base (ls ++ [.next (!nested) (.index ⟨[],.offset n⟩)]) (← take [.rb] t)

def arrow (ts : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "arg1",.comma,.word "arg2",.rp] (← beginConst "fn" ts)
  let t ← take [.arrow,.lc] (← AsyncFromSync.tight t)
  let t ← take [.word "arg1",.plus,.word "arg2",.semi,.rc] (← AsyncFromSync.start "return" t)
  AsyncFromSync.finish t

def invoke : Reader Operation := fun ts => do
  let (v,t) ← answer ts
  let (a,t) ← numberToken (← take [.word "fn",Optional.link,.lp] t)
  let (b,t) ← numberToken (← take [.comma] t)
  finish v "fn" [.next true (.apply [a,b])] (← take [.rp] t)

def member : Reader Operation := fun ts => do
  let (v,t) ← answer ts
  let (n,t) ← numberToken (← take [.word "obj",Optional.link,.word "c",.lp] t)
  finish v "obj" [field true "c",.next false (.apply [n])] (← take [.rp] t)

def mixed : Reader Program := fun ts => do
  let ((a,b),t) ← arrayDecl ts
  let (s,t) ← objectHead t
  let (n,t) ← numberToken (← take [.comma,.word "b",.colon,.lc,.word "val",.colon] t)
  let t ← take [.rc,.comma,.word "c",.lp,.word "arg1",.rp,.lc] t
  let (k,t) ← numberToken (← take [.word "arg1",.star] (← AsyncFromSync.start "return" t))
  let ((l,r),t) ← pair (← take [.semi,.rc,.comma,.word "arr",.colon] t)
  let (i,t) ← numberToken (← beginConst "i" (← take [.rc,.semi] t))
  let (u,t) ← offset false (← take [.semi] t)
  let (e,t) ← answer t
  let (v,t) ← finish e "obj" [field true "a"] (← take [.word "obj",Optional.link,.word "a"] t)
  let (w,t) ← invoke (← arrow t)
  let (x,t) ← offset true t
  let (e,t) ← answer t
  let t ← take [.word "obj",Optional.link,.word "b",.dot,.word "val"] t
  let (y,t) ← finish e "obj" [field true "b",field false "val"] t
  let (z,t) ← member t
  pure (⟨.mixed a b s n k l r i,[u,v,.arrow,w,x,y,z]⟩,t)

def script : Reader Program := fun ts => escaped ts <|> computed ts <|> mixed ts

end Read

end JsProof.Test262.ChainKey
