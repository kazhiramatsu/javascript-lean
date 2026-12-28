import Test262ChainAwaitHistory

/-!
Read each literal, await position, terminal dead expression and callback from the entire Script. Restrict the callback names, lexical scopes and optional links to these closed programs. Enforce no line terminator after async or return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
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
open AsyncEdge (Op World Driver Execution Transition)

def lex := Optional.lex

namespace Read

def caller (name : String) (ts : Tokens) : Option Tokens := do
  take [.word "function",.word name,.lp,.rp,.lc] (← AsyncFromSync.start "async" ts)

def finish : Reader Datum := fun ts => do
  let (d,t) ← ValueChoice.Read.data (← take [.comma] ts)
  pure (d,← take [.rp,.semi] t)

def pair : Reader (Nat × Nat) := fun ts => do
  let (x,t) ← numberToken (← take [.lb] ts)
  let (y,t) ← numberToken (← take [.comma] t)
  pure ((x,y),← take [.rb] t)

def index : Reader Nat := fun ts => do
  let (i,t) ← numberToken (← take [.lb] ts)
  pure (i,← take [.rb] t)

def resolve := take [.word "await",.word "Promise",.dot,.word "resolve",.lp]

def text : Reader Checks := fun ts => do
  let (s,t) ← textToken (← take [.word "await"] (← ChainFlow.Read.head ts))
  let (i,t) ← index (← take [Optional.link] t)
  let (a,t) ← finish t
  let (b,t) ← finish (← take [.word "await",.word "null",Optional.link,.word "a"]
    (← ChainFlow.Read.head t))
  pure (⟨⟨.unit s i,a⟩,[⟨.nil,b⟩],none,false⟩,t)

def head (nested : Bool) : Reader Probe := fun ts => do
  let t ← take [.word "await"] (← ChainFlow.Read.head ts)
  let (x,t) ← index (← if nested then take [.lc,.word "a",.colon] t else some t)
  let (i,t) ← index (← take (if nested then [.rc,Optional.link,.word "a"] else [Optional.link]) t)
  let (a,t) ← finish t
  pure (⟨.head nested x i,a⟩,t)

def bound : Reader (Nat × Nat) := fun ts => do
  let t ← take [.word "const",.word "b",.eq,.lc,.word "c",.colon] ts
  let (ns,t) ← pair t
  let t ← ChainFlow.Read.head (← take [.rc,.semi] t)
  pure (ns,← take [.word "b",Optional.link,.word "c"] t)

def direct : Reader (Nat × Nat) := fun ts => do
  let (ns,t) ← pair (← ChainFlow.Read.head ts)
  pure (ns,← take [Optional.link] t)

def keyProbe (nested : Bool) : Reader Probe := fun ts => do
  let ((x,y),t) ← if nested then bound ts else direct ts
  let (i,t) ← numberToken (← resolve (← take [.lb] t))
  let (a,t) ← finish (← take [.rp,.rb] t)
  pure (⟨.key nested x y i,a⟩,t)

def argument : Reader Probe := fun ts => do
  let t ← take [.word "function",.word "e",.lp,.word "val",.rp,.lc] ts
  let t ← take [.word "val",.semi,.rc] (← AsyncFromSync.start "return" t)
  let t ← take [.lc,.word "d",.colon,.word "e",.rc,Optional.link,.word "d",.lp]
    (← ChainFlow.Read.head t)
  let ((x,y),t) ← pair (← resolve t)
  let (i,t) ← index (← take [.rp,.rp] t)
  let (a,t) ← finish t
  pure (⟨.argument x y i,a⟩,t)

def slot : Reader Probe := fun ts => do
  let (x,t) ← numberToken (← take [.lb] (← ChainFlow.Read.head ts))
  let (y,t) ← numberToken (← resolve (← take [.comma] t))
  let (i,t) ← index (← take [.rp,.rb,Optional.link] t)
  let (a,t) ← finish t
  pure (⟨.slot x y i,a⟩,t)

def skipped (nested : Bool) : Reader Skipped := fun ts => do
  let t ← take [.word "undefined",Optional.link] (← ChainFlow.Read.head ts)
  let t ← if nested then take [.word "arr"] t else some t
  let t ← take [.lb,.word "await",.word "Promise",.dot,.word "reject",.lp,
    .word "new",.word "Error",.lp] t
  let (msg,t) ← textToken t
  let (a,t) ← finish (← take [.rp,.rp,.rb] t)
  pure (⟨nested,msg,a⟩,t)

def arrays (nested : Bool) : Reader Checks := fun ts => do
  let (a,t) ← head nested ts
  let (b,t) ← keyProbe nested t
  let (c,t) ← if nested then argument t else slot t
  let (d,t) ← skipped nested t
  pure (⟨a,[b,c],some d,nested⟩,t)

def helper : Reader Program := fun ts => do
  let t ← caller "checkAssertions" ts
  let (body,t) ← text t <|> arrays false t <|> arrays true t
  pure (.helper body,← take [.rc,.word "asyncTest",.lp,.word "checkAssertions",.rp,.semi] t)

def receiver : Reader Program := fun ts => do
  let t ← take [.word "await",.word "this",Optional.link,.word "a"]
    (← AsyncFromSync.start "return" (← caller "thisFn" ts))
  let t ← take [.word "thisFn",.dot,.word "call",.lp,.lc,.word "a",.colon,
    .word "Promise",.dot,.word "resolve",.lp] (← AsyncFromSync.endFunction t)
  let (x,t) ← numberToken t
  let t ← take [.rp,.rc,.rp,.dot,.word "then",.lp,.word "function",.lp,.word "arg",
    .rp,.lc] t
  let (a,t) ← ValueChoice.Read.data (← ChainFlow.Read.head t)
  let t ← take [.comma,.word "arg",.rp,.semi,.rc,.rp,.dot,.word "then",.lp,
    .word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (.receiver x a,t)

def script (withHelper : Bool) : Reader Program :=
  if withHelper then helper else receiver

end Read

end JsProof.Test262.ChainAwait
