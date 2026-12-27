import Test262DynamicStreamsLoad
import Test262DynamicReuseRead

/-!
Consume all source roles in each admitted producer. An array literal always has a trailing comma. The direct form must include the fourth import of the first path. The sequential generators have exactly three yields. Respect line terminators after async, yield and throw and before the arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take sameLine)
open DynamicSyntax.Read (arrow)
open DynamicReuse.Read (message)

inductive Form where
  | loop | generator | paired
  deriving Repr, DecidableEq

structure Program where
  paths : Paths
  values : Results
  unexpected : Text := []
  other : Option Results := none
  deriving Repr

def binding (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← ModuleAsync.Read.name ts
  guard (x != "asyncTest")
  return (x,t)

def header (generator : Bool) (ts : Tokens) : Option (String × Tokens) := do
  let t ← take [.word "async"] ts
  guard (sameLine t)
  let t ← take [.word "function"] t
  let t ← if generator then take [.star] t else pure t
  let (f,t) ← binding t
  return (f,← take [.lp,.rp,.lc] t)

def loop (tail : Bool) (ts : Tokens) : Option (String × Paths × Tokens) := do
  let (item,t) ← binding (← take [.word "for",.word "await",.lp,.word "let"] ts)
  let (a,t) ← DynamicReuse.Read.literal (← take [.word "of",.lb] t)
  let (b,t) ← DynamicReuse.Read.literal (← take [.comma] t)
  let (c,t) ← DynamicReuse.Read.literal (← take [.comma] t)
  let t ← if tail then take [.comma,.word "import",.lp,.str a,.rp] t else pure t
  return (item,⟨a,b,c⟩,← take [.comma,.rb,.rp,.lc] t)

def checkFailure (x : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str reason,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word x,.comma] ts | none
  return (reason,← message t)

def direct (ts : Tokens) : Option Program := do
  let (acc,t) ← binding (← take [.word "let"] ts)
  let (f,t) ← header false (← take [.eq,.lb,.rb,.semi] t)
  let (item,paths,t) ← loop true t
  let t ← take [.word acc,.dot,.word "push",.lp,.word item,.dot,.word "x",.rp,.semi,
    .rc,.rc,.word f,.lp,.rp,.dot,.word "then",.lp,.lp,.rp] t
  let t ← take [.lc,.word "throw"] (← arrow t)
  let ⟨.str unexpected,false⟩ :: t := t | none
  let (err,t) ← binding (← take [.rc,.comma] t)
  guard (Modules.distinct [acc,f,item,err])
  let t ← take [.lc,.word "assert",.dot,.word "compareArray",.lp,.word acc,.comma,.lb]
    (← arrow t)
  let (a,t) ← ModuleAsync.Read.literal t
  let (b,t) ← ModuleAsync.Read.literal (← take [.comma] t)
  let (reason,t) ← checkFailure err (← take [.rb,.rp,.semi] t)
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",
    .rp,.semi] t | none
  return ⟨paths,⟨a,b,reason⟩,unexpected,none⟩

def loopProducer (ts : Tokens) : Option (String × Paths × Tokens) := do
  let (f,t) ← header true ts
  let (item,paths,t) ← loop false t
  let t ← take [.word "yield"] t
  guard (sameLine t)
  return (f,paths,← take [.word item,.dot,.word "x",.semi,.rc,.rc] t)

def yielding (explicit : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "yield"] ts
  guard (sameLine t)
  let t ← if explicit then take [.word "await"] t else pure t
  let (value,t) ← DynamicReuse.Read.literal t
  return (value,← take [.semi] t)

def sequence (explicit : Bool) (ts : Tokens) : Option (String × Paths × Tokens) := do
  let (f,t) ← header true ts
  let (a,t) ← yielding explicit t
  let (b,t) ← yielding explicit t
  let (c,t) ← yielding explicit t
  return (f,⟨a,b,c⟩,← take [.rc] t)

end JsProof.Test262.DynamicStreams
