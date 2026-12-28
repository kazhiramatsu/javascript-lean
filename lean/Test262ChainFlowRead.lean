import Test262ChainFlowScript

/-!
Five disjoint setup grammars. Each operation list is matched against its whole spelling, including all optional operators, call/group delimiters, automatic semicolon insertion and no-line-terminator after return. Each assertion's literal remains a separate parsed input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainFlow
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

def lex := Optional.lex

namespace Read

def name : Base → Lexeme
  | .name x => .word x
  | .null => .word "null"
  | .undef => .word "undefined"

def connector (o : Bool) : List Lexeme := if o then [Optional.link] else []

def more (t : List Lexeme) : Part → List Lexeme
  | .group => [.lp] ++ t ++ [.rp]
  | .next o (.index (.field x)) => t ++ [if o then Optional.link else .dot,.word x]
  | .next o (.index (.nested b x)) =>
    t ++ connector o ++ [.lb,name b,Optional.link,.word x,.rb]
  | .next o (.index .increment) => t ++ connector o ++ [.lb,.increment,.word "x",.rb]
  | .next o (.apply .empty) => t ++ connector o ++ [.lp,.rp]
  | .next o (.apply .increment) => t ++ connector o ++ [.lp,.increment,.word "x",.rp]

def path (b : Base) (ls : List Part) := ls.foldl more [name b]

def head := take [.word "assert",.dot,.word "sameValue",.lp]

def expected (b : Base) (ls : List Part) : Reader Query := fun ts => do
  let (d,t) ← ValueChoice.Read.data (← head ts)
  let t ← take ([.comma] ++ path b ls ++ [.rp,.semi]) t
  pure (⟨b,ls,some d⟩,t)

def method (access call group : Bool) : Reader Query := fun ts => do
  let ls := style access call group
  let t ← take (path (.name "a") ls ++ [.comma]) (← head ts)
  let (d,t) ← ValueChoice.Read.data t
  pure (⟨.name "a",ls,some d⟩,← take [.rp,.semi] t)

def beginConst (x : String) := take [.word "const",.word x,.eq]

def receiver : Reader Program := fun ts => do
  let t ← take [.lc,.word "b",.lp,.rp,.lc] (← beginConst "a" ts)
  let t ← take [.word "this",.dot,.word "_b",.semi,.rc,.comma,.word "_b",.colon,
    .lc,.word "c",.colon] (← AsyncFromSync.start "return" t)
  let (n,t) ← numberToken t
  let (a,t) ← method true false false (← take [.rc,.rc,.semi] t)
  let (b,t) ← method true false true t
  let (c,t) ← method false true false t
  let (d,t) ← method false true true t
  let (e,t) ← method true true false t
  let (f,t) ← method true true true t
  pure (⟨.receiver n,[a,b,c,d,e,f]⟩,t)

def undefA (t : Tokens) := do take [.word "undefined",.semi] (← beginConst "a" t)

def computed : Reader Program := fun ts => do
  let t ← take [.lc,.word "e",.colon] (← beginConst "b" (← undefA ts))
  let (k,t) ← numberToken t
  let t ← beginConst "c" (← take [.rc,.semi] t)
  let t ← take [.lc,.rc,.semi,.word "c",.lb,.word "undefined",.rb,.eq] t
  let (n,t) ← numberToken t
  let t ← beginConst "d" (← take [.semi] t)
  let (m,t) ← numberToken (← take [.lb] t)
  let ls : List Part := [.next true (.index (.nested (.name "a") "b"))]
  let (a,t) ← expected (.name "a") ls (← take [.rb,.semi] t)
  let (b,t) ← expected (.name "c") ls t
  let (c,t) ← expected (.name "d") [.next true (.index (.nested (.name "b") "e"))] t
  pure (⟨.computed k n m,[a,b,c]⟩,t)

def field (x : String) : Part := .next true (.index (.field x))

def nested : Reader Program := fun ts => do
  let t ← take [.lc,.word "a",.colon,.lc,.word "b",.colon] (← beginConst "obj" ts)
  let (n,t) ← numberToken t
  let t ← take [.rc,.rc,.semi,.word "function",.word "fn",.lp,.rp,.lc] t
  let t ← take [.lc,.rc,.semi,.rc] (← AsyncFromSync.start "return" t)
  let ls := [field "a",field "b"]
  let (a,t) ← expected (.name "obj") ls t
  let (b,t) ← expected (.name "fn") (.next false (.apply .empty)::ls) t
  pure (⟨.nested n,[a,b]⟩,t)

def absent : Reader Program := fun ts => do
  let t ← take [.word "null",.semi] (← beginConst "nul" ts)
  let t ← take [.word "undefined",.semi] (← beginConst "undf" t)
  let (a,t) ← expected (.name "nul") [field "a"] t
  let (b,t) ← expected (.name "undf") [field "b"] t
  let (c,t) ← expected .null [field "a"] t
  let (d,t) ← expected .undef [field "b"] t
  pure (⟨.absent,[a,b,c,d]⟩,t)

def discarded (b : Base) (ls : List Part) : Reader Query := fun ts => do
  let t ← AsyncFromSync.finish (← take (path b ls) ts)
  pure (⟨b,ls,none⟩,t)

def counter : Reader Program := fun ts => do
  let t ← take [.word "let",.word "x",.eq] (← undefA ts)
  let (n,t) ← numberToken t
  let ks : List Part := [.next true (.index .increment)]
  let ls := field "b" :: longTail
  let (a,t) ← discarded (.name "a") ks (← take [.semi] t)
  let (b,t) ← discarded (.name "a") ls t
  let (c,t) ← discarded .undef ks t
  let (d,t) ← discarded .undef ls t
  let (e,t) ← expected (.name "x") [] t
  pure (⟨.counter n,[a,b,c,d,e]⟩,t)

def script : Reader Program := fun ts =>
  receiver ts <|> computed ts <|> nested ts <|> absent ts <|> counter ts

end Read

end JsProof.Test262.ChainFlow
