import Test262AsyncPrivateCallField

/-!
Distinguish synchronous startup observations, both constructor callbacks and the returned external promise. Require a single terminal then with the actual global $DONE as both handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrivateCall
open Values (Text Datum Number)
open Classes.DecimalKeys (splitBind)
open Classes.Elements (lineEnd block)

namespace Read

def functionName (ctor : Bool) (ts : Tokens) : Option Tokens := do
  let t ← assertStart ts
  let t ← if ctor then take [.word "this",.dot,.word "#m"] t
    else take [.word "c",.dot,.word "ref"] t
  message (← take [.dot,.word "name",.comma,text "#m"] t)

def callback (gen ctor : Bool) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.dot,.word "then",.lp] ts
  let t ← if gen then take [.lp,.lc,.word "value",.comma,.word "done",.rc,.rp] t
    else take [.word "value"] t
  let t ← take [.arrow,.lc] (← sameLine t)
  let t ← take [.word "value",.comma] (← assertStart t)
  let (n,t) ← literal t
  let t ← message t
  let t ← if gen then do
      let u ← take [.word "done",.comma,.word "true"] (← assertStart t)
      message u
    else some t
  let t ← if ctor then take [.rc,.comma,.word "$DONE"] t else take [.rc] t
  pure (n,← take [.rp,.semi] t)

def constructorBody (gen : Bool) (ts : Tokens) : Option (Datum × Tokens) := do
  if gen then
    let t ← take [.word "var",.word "ctorIter",.assign,.word "this",.dot,.word "#m",.lp,.rp,.semi] ts
    let t ← take [.word "var",.word "p",.assign,.word "ctorIter",.dot,.word "next",.lp,.rp,.semi] t
    let t ← take [.word "ctorPromise",.assign,.word "p"] t
    let (n,t) ← callback true true t
    pure (n,← functionName true t)
  else
    let t ← functionName true ts
    let t ← take [.word "ctorPromise",.assign,.word "this",.dot,.word "#m",.lp,.rp] t
    callback false true t

def instances (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "c",.assign,.word "new",.word "C",.lp,.rp,.semi] ts
  let t ← take [.word "var",.word "other",.assign,.word "new",.word "C",.lp,.rp,.semi] t
  let t ← has [.word "C",.dot,.word "prototype"] t
  let t ← has [.word "C"] t
  let t ← has [.word "c"] t
  let t ← take [.word "c",.dot,.word "ref",.comma,.word "other",.dot,.word "ref"]
    (← assertStart t)
  functionName false (← message t)

def external (gen : Bool) (ts : Tokens) : Option (Datum × Tokens) := do
  let t ← take [.word "ctorPromise",.dot,.word "then",.lp,.lp,.rp] ts
  let t ← take [.arrow,.lc] (← sameLine t)
  let t ← if gen then do
      let t ← take [.word "var",.word "iter",.assign,.word "c",.dot,.word "ref",.lp,.rp,.semi,
        .word "return"] t
      take [.word "iter",.dot,.word "next",.lp,.rp] (← sameLine t)
    else do
      let t ← take [.word "return"] t
      take [.word "c",.dot,.word "ref",.lp,.rp] (← sameLine t)
  let (n,t) ← callback gen false t
  let t ← take [.rc,.rp] t
  pure (n,← endChain t)

def method (ts : Tokens) : Option (Program × Tokens) := do
  let (expr,t) ← classHead (← helper ts)
  let (gen,d,t) ← setup t
  let (n,t) ← constructorBody gen t
  let t ← endClass expr (← take [.rc] t)
  let t ← instances t
  let (other,t) ← external gen t
  pure (⟨if gen then .generator else .method,expr,d,n,other⟩,t)

def script : Tokens → Option (Program × Tokens)
  | ⟨.word "var",l⟩::⟨.word "ctorPromise",m⟩::t =>
    method (⟨.word "var",l⟩::⟨.word "ctorPromise",m⟩::t)
  | t => field t

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,script,ok⟩ := splitBind ok
    cases tail with
    | nil => cases ok; exact script
    | cons => cases ok
  · intro ok
    rw [parse,ok]
    rfl

end JsProof.Test262.AsyncPrivateCall
