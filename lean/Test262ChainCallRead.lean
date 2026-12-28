import Test262ChainCallProgram

/-!
Reader for a fixed sequence of production forms with independent function-body literals and SameValue expectations. Every optional access and the entire tagged template is consumed. The return and arrow no-line-terminator restrictions and ASI after the object declaration are explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainCall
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

def lex := Scanner.lex false

namespace Read

def returning (f : String) (ts : Tokens) := do
  AsyncFromSync.start "return" (← take [.word "function",.word f,.lp,.rp,.lc] ts)

def arrow (f : String) (ts : Tokens) := do
  let t ← take [.lp,.rp] (← returning f ts)
  take [.arrow,.lc] (← AsyncFromSync.tight t)

def field (x : String) : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← take [.lc,.word x,.colon] ts)
  pure (n,← take [.rc] t)

def invoke : Link V Argument := .next false (.apply .empty)
def dot (name : String) : Link V Argument := .next true (.index (str name))

def beginning (ts : Tokens) : Option (Datum × Tokens) := do
  let (d,t) ← ValueChoice.Read.data (← ChainFlow.Read.head ts)
  pure (d,← take [.comma] t)

def endCheck := take [.rp,.semi]

def member (f x : String) (twice : Bool) : Reader Query := fun ts => do
  let (d,t) ← beginning ts
  let t ← take [.word f,.lp,.rp] t
  let t ← if twice then take [.lp,.rp] t else some t
  let t ← take [Optional.link,.word x] t
  let body := if twice then [invoke,invoke,dot x] else [invoke,dot x]
  pure (⟨.named f,body,d⟩,← endCheck t)

def method : Reader Query := fun ts => do
  let (d,t) ← beginning ts
  let t ← take [.word "obj",Optional.link,.word "fn",.lp,.rp] t
  pure (⟨.named "obj",[dot "fn",invoke],d⟩,← endCheck t)

def superCall : Reader Query := fun ts => do
  let t ← take [.word "class",.word "A",.lc,.rc,
    .word "class",.word "B",.word "extends",.word "A",.lc,
    .word "constructor",.lp,.rp,.lc] ts
  let (d,t) ← beginning t
  let t ← endCheck (← take [.word "super",.lp,.rp,Optional.link,.word "a"] t)
  let t ← take [.rc,.rc,.word "new",.word "B",.lp,.rp,.semi] t
  pure (⟨.superCall,[dot "a"],d⟩,t)

def index (f : String) : Reader Query := fun ts => do
  let (d,t) ← beginning ts
  let (i,t) ← numberToken (← take [.word f,.lp,.rp,.lb] t)
  let t ← take [.rb,Optional.link,.word "a"] t
  pure (⟨.named f,[invoke,.next false (.index (num i)),dot "a"],d⟩,← endCheck t)

def nested (x y : String) : Reader Query := fun ts => do
  let (d,t) ← beginning ts
  let t ← take [.word "fn6",.lp,.rp,.dot,.word x,Optional.link,.word y] t
  pure (⟨.named "fn6",[invoke,.next false (.index (str x)),dot y],d⟩,← endCheck t)

def tagged : Reader Query := fun ts => do
  let (d,t) ← beginning ts
  let (s,t) ← Scanner.template (← take [.word "fn7",.lp,.rp] t)
  let t ← take [Optional.link,.word "a"] t
  pure (⟨.named "fn7",[invoke,.next false (.apply (.tag s)),dot "a"],d⟩,← endCheck t)

def script : Reader Program := fun ts => do
  let (n,t) ← field "a" (← returning "fn" ts)
  let t ← take [.semi,.rc,.semi,.word "const",.word "obj",.eq,.lc,
    .word "fn",.lp,.rp,.lc] t
  let (m,t) ← numberToken (← AsyncFromSync.start "return" t)
  let t ← AsyncFromSync.finish (← take [.semi,.rc,.rc] t)
  let (a,t) ← member "fn" "a" false t
  let (b,t) ← member "fn" "b" false t
  let (c,t) ← method t
  let (d,t) ← superCall t
  let (x,t) ← field "a" (← AsyncFromSync.start "return" (← arrow "fn2" t))
  let t ← arrow "fn3" (← take [.semi,.rc,.semi,.rc] t)
  let t ← take [.word "null",.semi,.rc,.semi,.rc] (← AsyncFromSync.start "return" t)
  let (e,t) ← member "fn2" "a" true t
  let (f,t) ← member "fn3" "a" true t
  let (y,t) ← field "a" (← take [.lb] (← returning "fn4" t))
  let t ← returning "fn5" (← take [.rb,.semi,.rc] t)
  let t ← take [.lb,.rb,.semi,.rc] t
  let (g,t) ← index "fn4" t
  let (h,t) ← index "fn5" t
  let (z,t) ← field "b" (← take [.lc,.word "a",.colon] (← returning "fn6" t))
  let t ← take [.rc,.semi,.rc] t
  let (i,t) ← nested "a" "b" t
  let (j,t) ← nested "b" "c" t
  let (k,t) ← tagged (← take [.rc,.semi,.rc] (← arrow "fn7" t))
  let ds : List (String × Body) := [("fn",.result (.record n)),
    ("fn2",.arrow (.record x)),("fn3",.arrow (.value .null)),
    ("fn4",.result (.singleton y)),("fn5",.result .empty),
    ("fn6",.result (.nested z)),("fn7",.arrow (.value .undef))]
  pure (⟨ds,m,[a,b,c,d,e,f,g,h,i,j,k]⟩,t)

end Read

end JsProof.Test262.ChainCall
