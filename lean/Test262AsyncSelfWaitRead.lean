import Test262AsyncSelfWaitRun

/-!
Only the loop condition may contain a less-than sign. An identifier cannot spell #lt. The two leading omissions use ASI at line boundaries, with additional insertions permitted immediately before a closing brace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSelfWait
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (equal same_iff returns exact_test)
open ResourceStack (gate)
open Async (Outcome Job)
open AsyncSelfDone (void Machine Reaction encode decode reserve settle subscribe drain Fifo)
open HarnessSelf (Path resolve make readName)
open AsyncSelfDone (tail real clean Completed)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'<'::cs => do
    pure (⟨.word "#lt",line⟩ :: (← scan fuel false cs))
  | fuel+1,line,c::cs => do
    let (part,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan fuel part.after tail
    pure (part.emit line ts)

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | reject "syntax" "unsupported pending helper token"
  pure ts

namespace Decode
open AsyncFromSync (finish)
def setup (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "realDone",.eq,.word "$DONE",.semi,
    .word "var",.word "doneCalls",.eq,.number 0] ts
  let t ← take [.word "globalThis",.dot,.word "$DONE",.eq,.word "function",.lp,.rp,.lc,.word "doneCalls"]
    (← finish t)
  finish (← take [.increment,.semi,.rc] (← tight t))

def delay (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "function",.word "delay",.lp,.rp,.lc,.word "var",.word "later",.eq,
    .word "Promise",.dot,.word "resolve",.lp,.rp,.semi,.word "for",.lp,.word "var",.word "i",
    .eq,.number 0,.semi,.word "i",.word "#lt"] ts
  let (n,t) ← numberToken t
  guard (n ≤ 256)
  let t ← tight (← take [.semi,.word "i"] t)
  let t ← take [.increment,.rp,.lc,.word "later",.eq,.word "later",.dot,.word "then",.lp,.rp,
    .semi,.rc,.word "return"] t
  pure (n,← take [.word "later",.semi,.rc] (← tight t))

def spy (ts : Tokens) : Option Tokens := do
  let t ← tight (← take [.lp,.word "async"] ts)
  let t ← take [.word "function",.lp,.rp,.lc,.word "var",.word "neverSettlingThenable",.eq,
    .lc,.word "then",.colon,.word "function",.lp,.rp,.lc,.rc,.rc,.semi,.word "const",.word "p",
    .eq,.word "assert",.dot,.word "throwsAsync",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc,.word "return"] t
  let t ← finish (← take [.word "neverSettlingThenable"] (← tight t))
  let t ← take [.rc,.rp,.semi,.word "assert",.lp,.word "p",.word "instanceof",.word "Promise"] t
  take [.word "p",.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi,
    .rc,.rp,.lp,.rp] (← AsyncSelf.Decode.diagnostic t)

def watch (ts : Tokens) : Option Nat := do
  let t ← take [.dot,.word "then",.lp,.word "delay",.comma,.word "delay",.rp,
    .dot,.word "then",.lp,.word "function",.lp,.rp,.lc,.word "assert",.dot,.word "sameValue",
    .lp,.word "doneCalls",.comma] ts
  let (n,t) ← numberToken t
  guard (n ≤ 65535)
  let (_,t) ← textToken (← take [.comma] t)
  let t ← finish (← take [.rp] t)
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "realDone",.comma,.word "realDone",.rp,.semi] t
    | none
  pure n

end Decode

def parse (ts : Tokens) : Option Program := do
  let (n,t) ← Decode.delay (← Decode.setup ts)
  let count ← Decode.watch (← Decode.spy t)
  pure ⟨n,count⟩

end JsProof.Test262.AsyncSelfWait
