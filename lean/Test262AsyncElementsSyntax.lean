import Test262ClassProperties

/-!
A class with one distinguished public async method or async generator.
Only a normal return with a literal operand is allowed. The method is
installed in its actual position in the class. Its result is consumed
asynchronously, with a single explicit next request for a generator.

The observer has two different functions named $DONE. The inner local
declaration never escapes assertions(). Outside this scope the script
registers the real Test262 completion callback as both terminal handlers.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes Classes.WithProperties

structure Entry where
  onClass : Bool
  generator : Bool
  result : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

def key : Text := [109]  -- "m"

def Entry.target (e : Entry) : Target := ⟨"C", !e.onClass⟩

def Entry.receiver (e : Entry) : Target := ⟨if e.onClass then "C" else "c",false⟩

def Entry.request (e : Entry) : Request := ⟨e.target,key,none,false⟩

def Entry.call (e : Entry) : Invocation := ⟨e.receiver.name,"m",none,.undef⟩

def Entry.member (e : Entry) : Element :=
  let body : Body := { result := .value (.literal e.result) }
  ⟨e.onClass,if e.generator then .generator "m" ⟨[],body⟩ else .method "m" .ordinary body⟩

def Entry.setup (e : Entry) : List Step :=
  [.standard (.make "c" "C"),.standard (.own "c" false key false),
   if e.onClass then .standard (.own "C" true key false)
   else .same ⟨⟨"c",false⟩,"m"⟩ (.read ⟨⟨"C",true⟩,"m"⟩)]

def takeKinds : List Classes.Kind → Tokens → Option Tokens
  | [], ts => some ts
  | k :: ks, ts => eat k ts >>= takeKinds ks

def sameLine (ts : Tokens) : Option Tokens := do
  guard (!ts.head?.any Token.line)
  return ts

def entry (ts : Tokens) : Option (Entry × Tokens) := do
  let staticMark := eat (.word "static") ts
  let ts ← sameLine (← eat (.word "async") (staticMark.getD ts))
  let star := eat .times ts
  let ts ← takeKinds [.word "m",.lp,.rp,.lc,.word "return"] (star.getD ts)
  let (x,ts) ← literal (← sameLine ts)
  let ts ← eat .rc (← terminate ts)
  return (⟨staticMark.isSome,star.isSome,x⟩,ts)

def targetKinds (t : Target) : List Classes.Kind :=
  [.word t.name] ++ (if t.prototype then [.dot,.word "prototype"] else [])

def noOwn (t : Target) (ts : Tokens) : Option Tokens := do
  let ts ← takeKinds ([.word "assert",.lp,.bang,.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp] ++ targetKinds t ++
    [.comma,.text key,.rp]) ts
  terminate (← assertionEnd ts)

def beforeCall (e : Entry) (ts : Tokens) : Option Tokens := do
  let ts ← takeKinds [.word "var",.word "c",.assign,.word "new",.word "C",.lp,.rp] ts
  let ts ← noOwn ⟨"c",false⟩ (← terminate ts)
  let ts ← if e.onClass then noOwn ⟨"C",true⟩ ts else do
    let ts ← takeKinds [.word "assert",.dot,.word "sameValue",.lp,
      .word "c",.dot,.word "m",.comma,.word "C",.dot,.word "prototype",.dot,.word "m"] ts
    terminate (← assertionEnd ts)
  let ts ← takeKinds ([.word "verifyProperty",.lp] ++ targetKinds e.target ++
    [.comma,.text key,.comma,.lc,.word "enumerable",.colon,.word "false",.comma,
     .word "configurable",.colon,.word "true",.comma,.word "writable",.colon,.word "true",
     .comma,.rc,.comma,.lc,.word "restore",.colon,.word "true",.rc,.rp]) ts
  terminate ts

def callback (e : Entry) (ts : Tokens) : Option (Datum × Tokens) := do
  let ts ← takeKinds (targetKinds e.receiver ++ [.dot,.word "m",.lp,.rp] ++
    (if e.generator then [.dot,.word "next",.lp,.rp] else []) ++
    [.dot,.word "then",.lp,.word "function",.lp,.word "v",.rp,.lc,
     .word "assert",.dot,.word "sameValue",.lp,.word "v"] ++
    (if e.generator then [.dot,.word "value"] else []) ++ [.comma]) ts
  let (v,ts) ← literal ts
  let ts ← terminate (← assertionEnd ts)
  let ts ← if !e.generator then some ts else do
    let ts ← takeKinds [.word "assert",.dot,.word "sameValue",.lp,.word "v",.dot,
      .word "done",.comma,.word "true"] ts
    terminate (← assertionEnd ts)
  let ts ← takeKinds [.word "function",.word "assertions",.lp,.rp,.lc,
    .word "function",.word "$DONE",.lp,.word "error",.rp,.lc,
    .word "if",.lp,.word "error",.rp,.lc,.word "throw"] ts
  let ts ← takeKinds [.word "new",.word "Test262Error",.lp,
    .text ((bytes "Test262:AsyncTestFailure").map Char.toNat),.rp] (← sameLine ts)
  return (v,← takeKinds [.rc,.rc] (← terminate ts))

def finish (ts : Tokens) : Option Unit := do
  let ts ← sameLine (← takeKinds [.rc,.word "return"] ts)
  let ts ← takeKinds [.word "Promise",.dot,.word "resolve",.lp,.word "assertions",.lp,.rp,.rp] ts
  let ts ← takeKinds [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp]
    (← terminate ts)
  guard (← terminate ts).isEmpty

end JsProof.Test262.AsyncElements
