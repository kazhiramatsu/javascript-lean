import Test262AsyncYieldMethodAdapter

/-!
Read the paired return/throw clients. Any assertion over an explicit number or Boolean is preserved from the source. Null method, absent method and Promise return argument are distinct productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take numberToken booleanToken)
open GeneratorMeta (ascii flag num)

def counter (name : String) : List Lexeme := [.word "var",.word name,.eq,.number 0,.semi]

def countGetter (name counter : String) (returnsNull : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "get",.word name,.lp,.rp,.lc,.word counter,.addEq,.number 1,.semi] ts
  let ts ← if returnsNull then do
    take [.word "null",.semi] (← AsyncFromSync.start "return" ts)
    else pure ts
  take [.rc,.comma] ts

def setup (ts : Tokens) : Option (Form × Tokens) := do
  let t := take (counter "throwGets") ts
  let r := take (counter "returnGets") (t.getD ts)
  guard (!t.isSome || r.isSome)
  let f : Form := if t.isSome then .nullThrow else if r.isSome then .nullReturn else .missingReturn
  let ts ← take [.word "var",.word "asyncIterable",.eq,.lc,.lb,.word "Symbol",.dot,
    .word "asyncIterator",.rb,.colon,.word "function",.lp,.rp,.lc] (r.getD ts)
  let ts ← take [.word "this",.semi,.rc,.comma,.word "next",.colon,.word "function",.lp,.rp,.lc]
    (← AsyncFromSync.start "return" ts)
  let ts ← take [.lc,.word "value",.colon,.number 1,.comma,.word "done",.colon,
    .word "false",.rc,.semi,.rc,.comma] (← AsyncFromSync.start "return" ts)
  let ts ← match f with
    | .nullReturn => countGetter "return" "returnGets" true ts
    | .nullThrow => do
      countGetter "return" "returnGets" false (← countGetter "throw" "throwGets" true ts)
    | .missingReturn => pure ts
    | _ => none
  let ts ← generator "asyncGenerator" (← take [.rc,.semi] ts)
  let ts ← delegate "asyncIterable" ts
  let ts ← take ([.rc,.word "var",.word "asyncIterator",.eq,.word "asyncGenerator",.lp,.rp,
    .semi,.word "asyncIterator",.dot,.word "next",.lp,.rp] ++ thenCall ++
    [.word "function",.lp,.rp,.lc]) ts
  return (f,ts)

def numTest (lhs : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken (← take (same ++ lhs ++ [.comma]) ts)
  guard (n ≤ 1000)
  return (n,← take endCall ts)

def rejectTail (ts : Tokens) : Option Program := do
  let ts ← AsyncFromSync.start "return" ts
  let ts ← take ([.word "asyncIterator",.dot,.word "throw",.lp,.rp,.semi,.rc,.rp] ++
    thenCall ++ [.word "function",.lp,.word "result",.rp,.lc]) ts
  let ts ← AsyncFromSync.start "throw" ts
  let ts ← take ([.word "new",.word "Test262Error",.lp,
    .str (ascii "Promise should be rejected, got: "),.plus,.word "result",.dot,.word "value",
    .rp,.semi,.rc,.comma,.word "function",.lp,.word "err",.rp,.lc] ++ same ++
    [.word "err",.dot,.word "constructor",.comma,.word "TypeError",.rp,.semi]) ts
  let (a,ts) ← numTest [.word "throwGets"] ts
  let (b,ts) ← numTest [.word "returnGets"] ts
  let [] ← take ([.rc,.rp] ++ doneCall ++ [.semi]) ts | none
  return ⟨.nullThrow,[typeErrorConstructor,num a,num b]⟩

def promiseArg (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "var",.word "promise",.eq,.word "Promise",.dot,.word "resolve",
    .lp,.number 2,.rp] ++ thenCall ++ [.lp,.rp]) ts
  take [.number 3,.rp,.semi] (← arrow ts)

def resolveTail (f : Form) (ts : Tokens) : Option Program := do
  let ts ← if f = .missingReturn then promiseArg ts else pure ts
  let arg : Lexeme := if f = .missingReturn then .word "promise" else .number 2
  let ts ← take ([.word "asyncIterator",.dot,.word "return",.lp,arg,.rp] ++ thenCall ++
    [.word "function",.lp,.word "result",.rp,.lc]) (← AsyncFromSync.start "return" ts)
  let (n,ts) ← numTest [.word "result",.dot,.word "value"] ts
  let (done,ts) ← booleanToken (← take (same ++
    [.word "result",.dot,.word "done",.comma]) ts)
  let ts ← take endCall ts
  let (extra,ts) ← if f = .nullReturn then do
    let (count,ts) ← numTest [.word "returnGets"] ts
    pure ([num count],ts)
    else pure ([],ts)
  let [] ← take ([.rc,.rp,.semi,.rc,.rp] ++ doneCall ++ [.semi]) ts | none
  return ⟨f,[num n,flag done] ++ extra⟩

def methodClient (ts : Tokens) : Option Program := do
  let (f,ts) ← setup ts
  if f = .nullThrow then rejectTail ts else resolveTail f ts

def parse (ts : Tokens) := tokenClient ts <|> rawClient ts <|> arrayClient ts <|> methodClient ts

end JsProof.Test262.AsyncYieldMethod
